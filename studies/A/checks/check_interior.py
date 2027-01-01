#!/usr/bin/env python3
"""Deterministic interior VI_-1/9 checks for one tilted curvature transition.

Requires NumPy and SciPy. Integrate the Hubble and areal formulations
independently. Complex columns represent amplitudes, without conjugation
in the field equations. All comparisons are finite numerical tests.
"""
from math import cos, cosh, exp, sin, sqrt, tanh

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import jv, yv, jvp, yvp


m = 1.5
dstar = 12 / (4 + m*m)
tilt_ratio = 0.7
I = np.eye(4)
J = I[[2, 3, 0, 1]]
norm = np.linalg.norm


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def integrate(rhs, a, b, y, fine):
    sol = solve_ivp(rhs, (a, b), y, method="DOP853", dense_output=True,
                    rtol=2e-13 if fine else 2e-11, atol=2e-15 if fine else 2e-13,
                    max_step=0.025 if fine else 0.08)
    require(sol.success and np.isfinite(sol.y).all(), sol.message)
    return sol.sol


def hubble(y):
    """Hubble time rates for (x,z_H,r,b_H,n,a)."""
    x, z, r, b, n, a = y
    s = n*n + a*a
    return np.array([2*s*x - 6*b*b + 8*n*n, 2*s*z + 6*r*r - 4*n*n - 3*a*a,
                     (2*s-x-2*z)*r, (2*s+2*x+z)*b - 4*n*a,
                     -2*(1-s+x)*n + 3*b*a, (-2+2*s+z)*a])


def bridge(y):
    x, z, r, b, n, a = y
    d = 2-z
    return 2 / (d*d-a*a) * np.array([
        -d*(1+x)+2*a*a, sqrt(3)*(d*b-a*n), a*(1+x-2*d), sqrt(3)*(d*n-a*b)])


def source(U, N):
    X, Y, Z, W = U
    return np.array([N*X/2+Y*Y-W*W, (N/2-1-X)*Y+Z*W,
                     (N/2-1)*Z, (N/2+X)*W-Z*Y])


def jac(U, N):
    X, Y, Z, W = U
    return np.array([[N/2, 2*Y, 0, -2*W], [-Y, N/2-1-X, W, Z],
                     [0, 0, N/2-1, 0], [W, -Z, -Y, N/2+X]])


class State:
    """One event in the matched clock t. B is differentiated in tilted u."""
    def __init__(self, t, U, c, N, h, phase=0., B=None):
        self.U, self.c, self.N, self.h, self.phase = U, c, N, h, phase
        self.s = h*c
        self.lam = N/2-1
        self.M = 1 - U@U/4 + N/4
        self.F = source(U, N)
        self.r = exp(-t)
        self.ut = self.r*(1-self.s**2)/c
        self.B = (I-self.s*J)@self.F/(1-self.s**2) if B is None else B


def taub(t):
    return State(t, np.array([-m*tanh(m*t), 0., 0., m/cosh(m*t)]), exp(-t), 0., 0.)


class Return:
    """Constrained center with prescribed N(0) = eta and h = 0.7 eta."""
    def __init__(self, eta, left, right, fine, offset=0.):
        d = dstar + offset
        self.h = tilt_ratio*eta
        A = self.h*dstar
        r = sqrt(eta*(d*d-A*A)/12)
        q = d*(3-d)/3-r*r-A*A
        n = sqrt((q+sqrt(q*q-A*A))/2)
        require(n > m*dstar/(4*sqrt(3)) and r > 0 and A > 0, "center branch")
        self.y0 = np.array([-1., 2-d, r, A/(2*n), n, A])
        self.K = -2*sqrt(3)*r
        self.scale = np.array([1., 1., r, A, 1., A])
        self.fine = fine

        # Raw path uses the Hubble system in matched time. The last three
        # integrals are Phi/h, log(H), log(P_g Q_g^2), all zero at the center.
        def raw(t, V):
            y = V[:6]*self.scale
            x, z, _, _, n, a = y
            c = a/(self.h*(2-z))
            tau_t = exp(-t)/(c*(2-z))
            return np.r_[hubble(y)*tau_t/self.scale, c*exp(-t),
                         (3-2*(n*n+a*a))*tau_t, (3-x-2*z)*tau_t]

        # Independent areal evolution for U, log c, log(N/eta), Phi/h.
        def aug(t, V):
            a = State(t, V[:4], exp(V[4]), eta*exp(V[5]), self.h)
            return np.r_[a.ut*a.B, a.ut*a.lam, 2*a.ut*a.M, a.c*a.r]

        self.raw, self.aug = {}, {}
        self.eta = eta
        for sign, end in ((-1, left), (1, right)):
            if end*sign > 0:
                self.raw[sign] = integrate(raw, 0, end, np.r_[self.y0/self.scale, 0., 0., 0.], fine)
                self.aug[sign] = integrate(aug, 0, end, np.r_[bridge(self.y0), np.log(dstar/d), 0., 0.], fine)

    def branch(self, t):
        return -1 if t < 0 or 1 not in self.raw else 1

    def H(self, t):
        V = self.raw[self.branch(t)](t)
        y = V[:6]*self.scale
        d, a = 2-y[1], y[5]
        delta = d*d-a*a
        # Independent B from a complex-step directional derivative of the bridge.
        B = bridge(y+1j*1e-20*hubble(y)).imag * (d/delta/1e-20)
        return State(t, bridge(y), a/(self.h*d), 12*y[2]**2/delta,
                     self.h, self.h*V[6], B)

    def A(self, t):
        V = self.aug[self.branch(t)](t)
        return State(t, V[:4], exp(V[4]), self.eta*exp(V[5]), self.h, self.h*V[6])

    def residual(self, t):
        V = self.raw[self.branch(t)](t)
        x, z, r, b, n, a = V[:6]*self.scale
        u, v = self.H(t), self.A(t)
        X, _, Z, W = u.U
        require(0 < u.s < 0.5 and 0 < u.N < 1 and W > 0 and W+u.s*u.U[1] > 0,
                "tilt, twist or chart pivot")
        return max(abs(x*x+x*z+z*z+3*(r*r+b*b+n*n+a*a)-3), abs(x*a+2*b*n),
                   abs(exp(V[7]-V[8])*r/self.y0[2]-1), abs(Z+u.s*(X+4)),
                   abs(u.U@J@u.U-4*u.s*u.M), norm(u.U-v.U), norm(u.B-v.B),
                   abs(u.N/v.N-1), abs(u.c/v.c-1), abs(u.phase-v.phase))


def cut_in(a, k, C):
    """Regular inverse (16), columns in (p, f_X, N_w, beta) order."""
    X, Y, Z, W = a.U
    s, z = a.s, 1j*k*a.c
    p, d, nw, beta = C
    b = (W*beta-X*p)/2
    fw = nw+W*p
    fz = z*p-s*d
    fy = -((1-s*s)*Z*d+(X+s*Z)*z*p+(Y+s*W)*fw+(2*z-s*a.N)*b)/(W+s*Y)
    return np.array([d, fy, fz, fw, b, p])


def cut_out(a, v):
    X, _, _, W = a.U
    return np.array([v[5], v[0], v[3]-W*v[5], (2*v[4]+X*v[5])/W])


def lift(a, k, v, gauge):
    """From matched augmented data at the initial cut to raw tilted data."""
    f, b, p = v[:4], v[4], v[5]
    om, s = 1j*k, a.s
    Y = f - np.outer(a.h*a.B, gauge)
    g = b - a.h*a.M*gauge
    l = -(om+a.h*a.lam)*gauge
    p1 = p - a.h*(a.U[0]+4)*gauge
    w1 = (Y[3]-a.U[3]*l+s*Y[1]-(a.U[3]+s*a.U[1])*p1)/((om+3*a.h)*a.c)
    return np.exp(-om*a.phase)*np.vstack((Y, g, l, p1, w1))


def raw_rhs(a, k, y):
    """Unprojected variational equations, including both metric primitives."""
    v, g, l, p, w = y[:4], *y[4:]
    Fd = np.column_stack([source(a.U+1j*1e-20*e, a.N).imag/1e-20 for e in I])
    dv = np.linalg.solve(I+a.s*J, 1j*k*a.c*J@v+Fd@v+np.outer(a.N*a.U, g)
                         -np.outer(a.s*J@a.B, l))
    return a.ut*np.vstack((dv, (-a.U@v+a.N*g)/2, a.N*g,
                           v[0], (1+a.U[0])*w+v[1]-a.U[1]*p))


def project(a, k, y):
    v, g, l, p, _ = y[:4], *y[4:]
    coeff = a.h*l/(1j*k+a.h*a.lam)
    return np.exp(1j*k*a.phase)*np.vstack((
        v-np.outer(a.B, coeff), g-a.M*coeff, p-(a.U[0]+4)*coeff))


def constraints(a, k, y, v):
    w, g, l, p, q = y[:4], *y[4:]
    s, z = a.s, 1j*k*a.c
    row = J@a.U+s*a.U
    return max(norm((2*z-s*a.N)*g+row@w-2*s*a.M*l),
               norm(z*p-w[2]+a.U[2]*l-s*w[0]),
               norm((z+3*s)*q-w[3]+a.U[3]*l-s*w[1]+(a.U[3]+s*a.U[1])*p),
               norm((2*z-s*a.N)*v[4]+row@v[:4]),
               norm(z*v[5]-v[2]-s*v[0]))


def ambient(a, k):
    """Six-state generator after phase and time matching, cf. paper/uniform."""
    U, s, N = a.U, a.s, a.N
    alpha = a.h/(1j*k+a.h*a.lam)
    v = a.r/a.c
    L = np.zeros((6, 6), complex)
    L[:4, :4] = 1j*k*a.r*J + v*(I-s*J)@jac(U, N)
    L[:4, 4] = v*N*(I-s*J)@(U-alpha*a.F)
    L[4, :4] = -(a.ut*U+s*v*(J@U+s*U))/2
    L[4, 4] = a.ut*N*(0.5-alpha*a.M)+s*s*v*N/2
    L[5, 0], L[5, 2] = a.ut+s*s*v, s*v
    L[5, 4] = -a.ut*alpha*N*(U[0]+4)
    return L


def derivative_only(a, k):
    """Drop the scalar and solve for it algebraically, exposing the rank-one term."""
    alpha = a.h/(1j*k+a.h*a.lam)
    inv = (I-a.s*J)/(1-a.s*a.s)
    shift = -a.N*a.ut/(2j*k*a.c-a.s*a.N)
    rank = shift*np.outer(inv@a.U-alpha*a.B, J@a.U+a.s*a.U)
    return 1j*k*a.r*J+a.ut*inv@jac(a.U, a.N)+rank


def propagate(rhs, x0, left, right, fine):
    sol = integrate(lambda t, y: rhs(t, y.reshape(x0.shape)).ravel(),
                    left, right, np.asarray(x0, complex).ravel(), fine)
    return lambda t: sol(t).reshape(x0.shape)


def matrix_flow(A, n, left, right, fine):
    return propagate(lambda t, y: A(t)@y, np.eye(n), left, right, fine)


def basis(t, k, free=0):
    """Exact wall (0), incoming (+1) or outgoing (-1) free frame at chi=0."""
    z = k*exp(-t)
    T, S = tanh(m*t), 1/cosh(m*t)
    U = np.array([jv(0, z), yv(0, z), 0., 0.])
    V = np.array([0., 0., jv(m, z), yv(m, z)])
    dU = -z*np.array([jvp(0, z), yvp(0, z), 0., 0.])
    dV = -z*np.array([0., 0., jvp(m, z), yvp(m, z)])
    if free:
        return np.array([free*U, free*dU, m*V+free*dV, -free*V])
    beta = -S*U+T*V
    return np.array([-T*U-S*V, -T*dU-S*dV+m*S*beta, S*dU+m*V-T*dV, beta])


def compare_lift(ret, k, left, right, C):
    """Never reproject the integrated raw solution or enforce constraints mid-flight."""
    v0 = cut_in(ret.A(left), k, C)
    gauge = np.array([.31+.08j, -.19+.32j, .7j, -.42j])[:C.shape[1]]
    y0 = lift(ret.H(left), k, v0, gauge)
    raw = propagate(lambda t, y: raw_rhs(ret.H(t), k, y), y0, left, right, ret.fine)
    aug = propagate(lambda t, v: ambient(ret.A(t), k)@v, v0, left, right, ret.fine)
    deriv = propagate(lambda t, f: derivative_only(ret.A(t), k)@f,
                      v0[:4], left, right, ret.fine)
    star = propagate(lambda t, v: ambient(taub(t), k)@v,
                     cut_in(taub(left), k, C), left, right, ret.fine)
    errs = np.zeros(5)
    for t in np.linspace(left, right, 41):
        a, y, v = ret.H(t), raw(t), aug(t)
        err = [ret.residual(t), constraints(a, k, y, v), norm(project(a, k, y)-v),
               norm(deriv(t)-v[:4]), norm(cut_out(ret.A(t), v)-cut_out(taub(t), star(t)))]
        errs = np.maximum(errs, err)
    return raw, aug, star, errs


def regular(fine, scale=1.):
    left, right, k = -1.2, 1.2, .61
    ret = Return(.004*scale, left, right, fine, offset=.002*scale)
    _, aug, star, errors = compare_lift(ret, k, left, right, I)
    H0 = basis(left, k)
    taub_err = max(norm(cut_out(taub(t), star(t))@H0-basis(t, k))
                   for t in np.linspace(left, right, 41))
    # Backward propagation is an additional conditioning check.
    rev = propagate(lambda t, v: ambient(ret.A(t), k)@v, aug(right), right, left, fine)
    rev_err = norm(rev(left)-aug(left))
    C1, C0 = cut_out(ret.A(right), aug(right)), cut_out(taub(right), star(right))
    F0, F1 = basis(left, k, 1), basis(right, k, -1)
    actual = np.linalg.solve(F1, C1@F0)
    model = np.linalg.solve(F1, basis(right, k)@np.linalg.solve(H0, F0))
    gaps = [norm(C1-C0)/norm(C0), norm(actual-model)/norm(model)]
    return np.r_[errors, taub_err, rev_err, gaps], aug(right)


def signal(a, k, f, b, p):
    chi = 4+a.U[0]-2*a.M
    phi = a.B[0]+a.U@a.B
    return -(1j*k*a.c*(f[0]+a.U@f-phi*(p-2*b)/chi)).imag


def crest(L, fine, exponent=4):
    k = exp(-L)
    ret = Return(.01*k**exponent, -L, 0., fine)
    T, S = -tanh(m*L), 1/cosh(m*L)
    V = cos(1)+sin(1)
    dV = m*V-cos(1)
    C = np.array([[-S*V], [S*(m*T*V-dV)], [m*V-T*dV], [T*V]])
    raw, aug, star, err = compare_lift(ret, k, -L, 0., C)
    y, v, w = raw(0)[:, 0], aug(0)[:, 0], star(0)[:, 0]
    # The raw gauge variable l is nonzero. Read the clock using p1 and g1.
    raw_value = signal(ret.H(0), k, y[:4], y[4], y[6])
    value = signal(ret.A(0), k, v[:4], v[4], v[5])
    model = signal(taub(0), k, w[:4], w[4], w[5])
    exact = (111/50)*(cos(k)+k*sin(k))-k*k*cos(k)
    return np.array([k, ret.K, value, sqrt(k)*value, exact, abs(raw_value-value),
                     abs(sqrt(k)*model-exact), max(err[:4])])


def infrared(eta, fine):
    """The singular input in the f norm is e_Y. The matched clock interval is fixed."""
    end = .15
    ret = Return(eta, 0., end, fine)

    def transfer(A, n):
        return matrix_flow(A, n, 0., end, fine)(end)

    def f_gap(k):
        D = transfer(lambda t: derivative_only(ret.A(t), k), 4)
        S = transfer(lambda t: derivative_only(taub(t), k), 4)
        return D, norm((D-S)[:, 1])

    k = eta
    A = ret.A(0)
    rank = derivative_only(A, k)-ambient(A, k)[:4, :4]
    sv = np.linalg.svd(rank, compute_uv=False)
    D, contrast = f_gap(k)
    _, floor_gap = f_gap(sqrt(eta))
    # Compare the limiting 4x4 transfer, not only its generator at the center.
    alpha0 = tilt_ratio/(1j-tilt_ratio)

    def limit(t):
        a = taub(t)
        r = 0.5j*exp((3-m*m/2)*t)
        return jac(a.U, 0.)+r*np.outer(a.U-alpha0*a.B, J@a.U)

    limiting_err = norm(D-transfer(limit, 4), 2)
    b = -(J@A.U+A.s*A.U)[1]/(2j*k*A.c-A.s*A.N)
    special = np.r_[I[:, 1], b, 0.].reshape(6, 1)
    seed = lift(ret.H(0), k, special, np.array([.17-.09j]))
    y = propagate(lambda t, y: raw_rhs(ret.H(t), k, y), seed, 0., end, fine)(end)
    raw_err = norm(project(ret.H(end), k, y)[:4, 0]-D[:, 1])
    aug_diff, cut_diff = [], []
    for freq in (.01*eta, eta, sqrt(eta), 1., 8.):
        P = transfer(lambda t: ambient(ret.A(t), freq), 6)
        S = transfer(lambda t: ambient(taub(t), freq), 6)
        aug_diff.append(norm(P-S, 2))
        real_cut = cut_out(ret.A(end), P@cut_in(A, freq, I))
        ref_cut = cut_out(taub(end), S@cut_in(taub(0), freq, I))
        cut_diff.append(norm(real_cut-ref_cut, 2))
    return np.array([rank[3, 1].imag, k*abs(b), contrast, floor_gap, limiting_err,
                     max(aug_diff), max(cut_diff), sv[1], raw_err])


def run(fine):
    regular_case = regular(fine)
    crests = np.array([crest(L, fine) for L in range(1, 5)])
    limits = np.array([infrared(eta, fine) for eta in (1e-2, 1e-4, 1e-6, 1e-8)])
    return (*regular_case, crests, limits)


def main():
    np.set_printoptions(precision=7, linewidth=155)
    err, out, crests, limits = run(True)
    _, coarse, crest0, limit0 = run(False)
    refine = np.array([norm(out-coarse), np.max(abs(crests[:, 2]-crest0[:, 2])),
                       np.max(abs(limits[:, :7]-limit0[:, :7]))])
    print("m=1.5, d*=1.92. Regular test: N0=.004, dc=1.922, k=.61, t in [-1.2,1.2]")
    print("background | constraints | projected raw-aug | f-only | cut gap | Taub Bessel | reverse | relative cut | relative free")
    print(err)
    near, _ = regular(True, .01)
    print("Same test with N0, dc-d* and h reduced by a factor 100")
    print(near)
    print("Crests L=1,...,4: k | K | I_sin | sqrt(k) I_sin | Taub exact | raw gap | Taub gap | max residual")
    print(crests)
    slower = crest(4, True, exponent=2)
    print("Crest with slower return N0=.01*k^2 at L=4")
    print(slower)
    print("Infrared N0=1e-2,1e-4,1e-6,1e-8: Im(rank_WY) | k |b| | f gap | floor gap | limit error | ambient | cut | sv2 | raw gap")
    print(limits)
    print("Refinement: regular endpoint | crest | infrared")
    print(refine)
    require(max(err[[0, 1, 2, 3, 5, 6]]) < 2e-8, "regular residual")
    require(max(near[[0, 1, 2, 3, 5, 6]]) < 2e-8, "closer return residual")
    require(np.all(near[7:] < err[7:]/50), "decrease of the two regular gaps")
    require(max(crests[:, 5:].ravel()) < 2e-7 and max(slower[5:]) < 2e-7, "crest residual")
    require(max(abs(crests[:, 3]-crests[:, 4])) < .001 and abs(crests[-1, 3]-111/50) < .01,
            "scaled crest")
    require(max(limits[:, 7:].ravel()) < 2e-8, "rank or raw lift residual")
    require(abs(limits[-1, 0]-m*m/2) < 1e-6 and abs(limits[-1, 1]-m/2) < 1e-6,
            "rank-one coefficient or b scaling")
    require(limits[-1, 2] > .1 and limits[-1, 3] < 1e-4, "low-frequency contrast")
    require(max(limits[-1, 4:7]) < 1e-6, "transfer limit or regular comparison")
    require(max(refine) < 2e-7, "refinement")
    print("PASS (finite numerical checks only)")


if __name__ == "__main__":
    main()


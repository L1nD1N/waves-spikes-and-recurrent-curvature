#!/usr/bin/env python3
"""Check the two signed curvature responses of the Taub wave.

Run with Python 3, SymPy and mpmath. No local modules or data files required.
The curvature calculation takes the metric and its variation as input. It
does not use a 3+1 curvature decomposition, the wave-map constraints, or
evolution equations for the metric coefficients. The only differential
equation imposed on the mode is the scalar Bessel equation.
"""
from itertools import combinations

import mpmath as mp
import sympy as sp

t, x, phase = sp.symbols("t X phi", real=True)
d, h, z, u, v = sp.symbols("d h z u v", real=True)
m, r = sp.symbols("m r", positive=True)
M = d**2 + h**2
indices = range(4)
planes = list(combinations(indices, 2))
eta = sp.diag(-1, 1, 1, 1)
zero = sp.zeros(4)


def check_zero(name, expr):
    """Raise even when Python runs with optimization enabled."""
    terms = list(expr) if isinstance(expr, sp.MatrixBase) else [expr]
    for term in terms:
        if sp.cancel(term) != 0:
            raise AssertionError(f"{name} failed for {sp.factor(term)}")


def metric_jet():
    """Differentiate the exact coordinate metric at an arbitrary event.

    t = tau - tau0, X = (x_original - x0)/R0, phi = kappa*x0.
    Constant changes of the Killing coordinates remove the central Q and
    normalize the lengths at the event after division by N0 squared.
    W = cosh(m*(tau0+t))/cosh(m*tau0), U = V(tau0+t)/m.
    d = m*tanh(m*tau0), h = m*sech(m*tau0), z = kappa*R0.
    The background lapse squared in these units is A. D and G are the
    two squared Killing lengths before the shear Q.
    """
    W = sp.Function("W")(t)
    U = sp.Function("U")(t)
    A = sp.exp(-(4 + M)*t/2)*W
    D = 1/W
    G = sp.exp(-2*t)*W
    Q = h*x

    # Perturb the primitive fields P, lambda and Q at fixed coordinates.
    # In the normalized fiber coordinates Q has gained a constant factor exp(P0).
    dp = -h*U*sp.cos(phase + z*x)/W
    dlambda = -2*dp
    dq = (M*W*U - W.diff(t)*U.diff(t))*sp.sin(phase + z*x)/z
    eps = sp.Symbol("eps")
    lapse = A*sp.exp(eps*dlambda/2)
    length = D*sp.exp(eps*dp)
    shear = Q + eps*dq
    metric = sp.diag(-lapse, sp.exp(2*t)*lapse, length, G*sp.exp(-eps*dp))
    metric[2, 3] = metric[3, 2] = length*shear
    metric[3, 3] += length*shear**2
    forms = (metric.subs(eps, 0), metric.diff(eps).subs(eps, 0))

    # W'' = M W, U'' = (M - z^2 exp(-2t)) U. Third derivatives
    # occur because the primitive shear already contains U'.
    jets = {W: 1, W.diff(t): d, W.diff(t, 2): M, W.diff(t, 3): M*d,
            U: u, U.diff(t): v, U.diff(t, 2): (M - z**2)*u,
            U.diff(t, 3): (M - z**2)*v + 2*z**2*u}

    def evaluate(matrix):
        return matrix.applyfunc(
            lambda f: sp.expand(f.xreplace(jets).subs({t: 0, x: 0})))

    def partial(*coords):
        if any(i > 1 for i in coords):
            return zero, zero
        variables = [(t, x)[i] for i in coords]
        return tuple(evaluate(g.diff(*variables) if coords else g) for g in forms)

    g = partial()
    check_zero("central normalization", g[0] - eta)
    dg = [partial(i) for i in indices]
    ddg = [[partial(i, j) for j in indices] for i in indices]
    return g, dg, ddg


# Each pair represents the value and first variation of a matrix.
def plus(*pairs):
    return tuple(sum(row[1:], row[0]) for row in zip(*pairs))


def minus(pair, other):
    return tuple(a - b for a, b in zip(pair, other))


def times(*pairs):
    a, da = pairs[0]
    for b, db in pairs[1:]:
        a, da = a*b, da*b + a*db
    return a, da


def expanded(pair):
    return tuple(a.applyfunc(sp.expand) for a in pair)


def curvature(g, dg, ddg):
    """Compute R^a_{bkl} by differentiating the connection matrices."""
    gi = eta, -eta*g[1]*eta
    check_zero("inverse", times(gi, g)[1])

    def lower(i, derivatives):
        # The matrix has entries Gamma_{a,ib}. The outer index of
        # derivatives is the differentiation coordinate.
        return tuple(sp.Matrix(4, 4, lambda a, b: (
            derivatives[i][n][a, b] + derivatives[b][n][a, i]
            - derivatives[a][n][i, b])/2) for n in (0, 1))

    connection = [expanded(times(gi, lower(i, dg))) for i in indices]

    def differentiated(k, i):
        if k > 1:
            return zero, zero
        return expanded(times(gi, minus(lower(i, ddg[k]),
                                        times(dg[k], connection[i]))))

    R = {}
    for k, l in planes:
        comm = minus(times(connection[k], connection[l]),
                     times(connection[l], connection[k]))
        R[k, l] = expanded(plus(comm, minus(differentiated(k, l),
                                            differentiated(l, k))))
        R[l, k] = tuple(-item for item in R[k, l])
    for k in indices:
        R[k, k] = zero, zero

    for n in (0, 1):
        ricci = sp.Matrix(4, 4, lambda b, l:
                          sum(R[k, l][n][k, b] for k in indices))
        check_zero(f"vacuum Ricci tensor, order {n}", ricci)

    # In vacuum the full four-dimensional Weyl tensor equals Riemann.
    covariant = {kl: expanded(times(g, R[kl])) for kl in planes}
    C = tuple(sp.Matrix(6, 6, lambda i, j:
                        covariant[planes[j]][n][planes[i]]) for n in (0, 1))
    for n in (0, 1):
        check_zero("pair symmetry", C[n] - C[n].T)
    return C, gi


def invariants(g, C, gi):
    """Use ordered bivector indices a<b, with no double counting."""
    def wedge(a, b):
        return sp.Matrix(6, 6, lambda i, j: (
            a[planes[i][0], planes[j][0]]*b[planes[i][1], planes[j][1]]
            - a[planes[i][0], planes[j][1]]*b[planes[i][1], planes[j][0]]))

    H = wedge(gi[0], gi[0]), wedge(gi[1], gi[0]) + wedge(gi[0], gi[1])
    # epsilon_0123 = -sqrt(-det(g)) gives +16 E:B for C dot star C
    # when B_ij = C_{klj0} for cyclic (i,k,l).
    vol = sp.Matrix(6, 6, lambda i, j: -sp.LeviCivita(*planes[i], *planes[j]))
    dvol = (eta*g[1]).trace()/2
    star = expanded(times((vol, dvol*vol), H))
    check_zero("Hodge square", star[0]**2 + sp.eye(6))
    check_zero("variation of Hodge square", times(star, star)[1])
    op = expanded(times(C, H))
    check_zero("Weyl and Hodge commute", minus(times(star, op),
                                                times(op, star))[0])
    check_zero("varied commutator", minus(times(star, op),
                                          times(op, star))[1])
    op2 = expanded(times(op, op))
    dual2 = expanded(times(star, op2))
    dual3 = times(dual2, op)

    def trace(pair, multiplier):
        bg, change = [sp.expand(multiplier*a.trace()) for a in pair]
        check_zero("homogeneous scalar", bg.diff(phase))
        crest = change.subs(phase, 0)
        check_zero("arbitrary-phase scalar", change - crest*sp.cos(phase))
        return bg, crest

    # trace(op^2) counts each unordered index pair once. In the complex
    # representation op acts by -(E+iB), star by -i, and the real trace
    # is twice the real part of the complex trace.
    return trace(op2, 4), trace(dual2, 4), trace(dual3, -sp.Rational(1, 2))


def check_finite_formula(scalars):
    """Test the proposed frame formulas against the coordinate result.

    Only this comparison function uses the proposed electric and magnetic
    diagonal entries. It contributes no input to the other checks.
    """
    a = 1 - d
    j, b, q = (1 - a**2 - h**2)/4, (a - 1)/2, -(a + 1)/2
    E = sp.Matrix([-j - h**2/2, b*(j + q) + h**2/2, q*(j + b) - h**2/2])
    B = h*sp.Matrix([b - q, j - 2*b + q, b - j])/2
    spatial = sp.Matrix([0, 1, -1])/2

    def vary(row):
        return (d*row.diff(h) - h*row.diff(d))*(d*u - v)

    E1 = vary(E) - z**2*h*u*spatial
    B1 = vary(B) - z**2*d*u*spatial
    F = 8*(E.dot(E) - B.dot(B))
    F1 = 16*(E.dot(E1) - B.dot(B1))
    P = 16*E.dot(B)
    P1 = 16*(E.dot(B1) + E1.dot(B))
    T = sum(3*e**2*b - b**3 for e, b in zip(E, B))
    T1 = sum(6*e*b*de + 3*(e**2 - b**2)*db
             for e, b, de, db in zip(E, B, E1, B1))
    for (name, order, base, variation), (bg, ch) in zip(
            (("K", 2, F, F1), ("Pi", 2, P, P1), ("cubic", 3, T, T1)), scalars):
        check_zero(name + " background", bg - base)
        # Coordinate calculation divided the metric by a constant N0^2.
        # Frame formulas absorb the perturbed lapse, with delta log N = h*u/2.
        check_zero(name + " first variation", ch - variation + order*h*u*base)


def time_derivative(f, degree):
    # The metric scaling in metric_jet is fixed in taking a time derivative.
    # Restore the change of central lapse between adjacent normalizations.
    return sp.expand(h**2*f.diff(d) - d*h*f.diff(h)
                     + sp.Rational(degree, 2)*(4 + M - 2*d)*f)


def check_limits(scalars):
    """Extract the two fixed-K leading asymptotic responses algebraically.

    For the dominant small-z solution put U=V/m and v=U'. At entry,
    U/gamma ~ h/(2*m^2) and v/U -> m. At exit, h*U/gamma -> 2 and
    v/U = m - z^2/(2*(m-1)) + higher terms on the dominant branch.
    Expand in h^2 with d = m - h^2/(2m) + ... and z^2 = r^2*h^2/m^2.
    This checks the coefficients. Remainder bounds require separate analysis.
    """
    (K, dK), *odd = scalars
    Kt = time_derivative(K, 2)
    a = 1 - d
    check_zero("Kasner curvature", K.subs(h, 0) - (a**2 - 1)**2*(a**2 + 3)/4)
    check_zero("parity of K", K.subs(h, -h) - K)
    check_zero("parity of delta K", dK.subs(h, -h) + dK)

    def at(f, sign=1):
        return f.subs({h: 0, z: 0, d: sign*m})

    def combine(f):
        return sp.expand(f.diff(u) + m*f.diff(v))

    b_i = 3 + (1 + m)**2
    b_o = 3 + (1 - m)**2
    c2 = (m + 2)/((m - 1)*(2 - m)*(4 - m))
    ratio = (2 - m)**2/m**2
    check_zero("clock derivative", at(Kt) - b_o*at(K))
    delta_K_exit = 2*at(combine(dK).diff(h))
    check_zero("clock variation", delta_K_exit + 4*at(K))
    out = []
    gains = []
    for order, (I, dI) in enumerate(odd, 2):
        check_zero("odd invariant parity", I + I.subs(h, -h))
        check_zero("odd response parity", dI - dI.subs(h, -h))
        check_zero("frequency parity", dI - dI.subs(z, -z))
        coeff = I.diff(h).subs(h, 0)
        if order == 2:
            expected = 2*a*(a + 3)*K.subs(h, 0)/((a - 1)*(a**2 + 3))
        else:
            expected = -3*a*(a - 1)**3*(a + 1)**2*(a + 3)/64
        check_zero("tail normalization", coeff - expected)
        # h=0 freezes the Taub family to the exact free Kasner modes
        # on BOTH ends. Then z*w=d^2*u-d*v and z*rho=z^2*d*u.
        if order == 2:
            q = K.subs(h, 0)*8*a/((a - 1)*(a + 1)*(a**2 + 3))
        else:
            q = -3*a*(a - 1)**2*(a + 1)**2/32
        check_zero("free cross polarization",
                   dI.subs(h, 0) - coeff*(d**2*u - d*v) - q*z**2*d*u)
        # For 0<m<2 both square roots below are positive.
        root_i = m*(2 + m)*sp.sqrt(b_i)/2
        root_o = m*(2 - m)*sp.sqrt(b_o)/2
        check_zero("incoming clock scale", root_i**2 - at(K, -1))
        check_zero("outgoing clock scale", root_o**2 - at(K))
        gains.append(sp.factor(-b_i*at(coeff)*root_i**order
                               /(b_o*at(coeff, -1)*root_o**order)))

        c = combine(dI)
        incoming = sp.factor(at(c, -1)/(2*m**2*at(coeff, -1)))
        check_zero("incoming coefficient", incoming - 1)
        check_zero("outgoing divergent term", at(c))
        # The vanishing in the previous check removes the unknown O(h)
        # correction to the outgoing U/gamma at every fixed r.
        delta_I = at(c.diff(h, 2) - c.diff(d)/m
                     + (c.diff(z, 2) - dI.diff(v)/(m - 1))*r**2/m**2)
        drift = at(time_derivative(I, order).diff(h))*delta_K_exit/at(Kt)
        # At fixed z, subtract the exact free mode before expanding.
        # Setting z=0, v=m*u in the O(h^2) coefficient avoids any
        # division by the tail derivative and is regular at m=1,4.
        offset = sp.factor(at(c.diff(h, 2) - c.diff(d)/m) - drift)
        check_zero("unnormalized offset", offset + b_i*at(coeff)/b_o)
        outgoing = sp.factor((delta_I - drift)/at(coeff))
        out.append(outgoing)
        c_target = c2 if order == 2 else ratio*c2
        check_zero("fixed-K outgoing law", outgoing + b_i/b_o - c_target*r**2)
        print(f"order {order}: entry = {incoming}, exit offset = "
              f"{sp.factor(outgoing.subs(r, 0))}, "
              f"slope in r^2 = {sp.factor(outgoing.diff(r, 2)/2)}")

    check_zero("projected offset", (out[1] - ratio*out[0])/(1 - ratio) + b_i/b_o)
    check_zero("projected spatial term", (out[0] - out[1])/(1 - ratio) - c2*r**2)
    r2 = b_i/(b_o*c2)
    check_zero("quadratic zero", out[0].subs(r**2, r2))
    check_zero("cubic at quadratic zero", out[1].subs(r**2, r2) + (1 - ratio)*b_i/b_o)
    check_zero("cubic zero", out[1].subs(r**2, r2/ratio))
    print("Both cancellation radii and both projected combinations agree exactly.")
    check_zero("quadratic transfer", gains[0] - (1-m)*(4-m)*b_i**2
               /((1+m)*(4+m)*b_o**2))
    check_zero("cubic transfer", gains[1] - gains[0]*(2+m)*sp.sqrt(b_i)
               /((2-m)*sp.sqrt(b_o)))
    print("Free modes, unnormalized offsets, and both raw transfer laws agree.")


def raw_metric_check(jets):
    """Check all 192 coordinate-jet entries against the unscaled metric.

    The test uses an event away from both the center and a wave crest.
    Centered differences in the original metric also check the reduction
    to W and U, including the derivatives of the primitive shear.
    """
    g, dg, ddg = jets
    tau0, x0, order, kappa = map(mp.mpf, ("0.31", "0.37", "1.37", "0.8"))
    step = mp.mpf("1e-30")

    def background(tau):
        log_cosh = mp.log(mp.cosh(order*tau))
        return tau - log_cosh, -(1 + order**2)*tau + 2*log_cosh

    def mode(tau):
        arg = kappa*mp.exp(-tau)
        V = mp.bessely(order, arg)
        Vt = arg*(mp.bessely(order+1, arg) - mp.bessely(order-1, arg))/2
        return arg, V, Vt

    P0, lam0 = background(tau0)
    N0 = mp.exp((lam0 - 3*tau0)/4)
    B0, C0 = mp.exp((P0 - tau0)/2), mp.exp((-P0 - tau0)/2)
    R0 = mp.exp(-tau0)
    jacobian = mp.diag([1, R0, N0/B0, N0/C0])
    jacobian[2, 3] = -order*x0*N0/C0
    values = {}
    for i in (-1, 0, 1):
        tau = tau0 + i*step
        P, lam = background(tau)
        arg, V, Vt = mode(tau)
        p = -mp.sech(order*tau)*V
        w = (order*V - mp.tanh(order*tau)*Vt)/arg
        for j in (-1, 0, 1):
            coord = x0 + R0*j*step
            q_change = mp.exp(-P)*w*mp.sin(kappa*coord)
            p_change = p*mp.cos(kappa*coord)
            for k in (-1, 0, 1):
                shape = P + k*step*p_change
                shear = order*coord + k*step*q_change
                lam1 = lam - 2*k*step*p_change
                lap2 = mp.exp((lam1 - 3*tau)/2)
                len2 = mp.exp(shape - tau)
                raw = mp.diag([-lap2, lap2*mp.exp(2*tau), len2,
                               mp.exp(-shape - tau) + len2*shear**2])
                raw[2, 3] = raw[3, 2] = len2*shear
                values[i, j, k] = jacobian.T*raw*jacobian/N0**2

    weights = ({0: 1}, {-1: -mp.mpf("0.5"), 1: mp.mpf("0.5")},
               {-1: 1, 0: -2, 1: 1})
    arg, V, Vt = mode(tau0)
    params = (order*mp.tanh(order*tau0), order*mp.sech(order*tau0),
              arg, V/order, Vt/order, kappa*x0)
    worst = mp.mpf(0)
    for it, ix, pair in ((0, 0, g), (1, 0, dg[0]), (0, 1, dg[1]),
                         (2, 0, ddg[0][0]), (1, 1, ddg[0][1]), (0, 2, ddg[1][1])):
        for ie, exact in enumerate(pair):
            target = sp.lambdify((d, h, z, u, v, phase), exact, "mpmath")(*params)
            diff = mp.zeros(4)
            for i, wi in weights[it].items():
                for j, wj in weights[ix].items():
                    for k, wk in weights[ie].items():
                        diff += wi*wj*wk*values[i, j, k]
            diff /= step**(it + ix + ie)
            worst = max(worst, max(abs(q) for q in diff - target))
    if worst > mp.mpf("1e-49"):
        raise AssertionError(f"unscaled metric jet mismatch: {worst}")
    print("Maximum absolute discrepancy in 192 raw metric jet entries:",
          mp.nstr(worst, 5))


def bessel_checks(scalars):
    """Evaluate only the independent coordinate contractions in these tests."""
    (K, deltaK), *odd = scalars
    rows = [K, deltaK, time_derivative(K, 2)]
    normalizers = [K.subs(h, 0)]
    for j, (I, change) in enumerate(odd, 2):
        rows.extend([change, time_derivative(I, j)])
        normalizers.append(I.diff(h).subs(h, 0))
    evaluate = sp.lambdify((d, h, z, u, v), rows, "mpmath", cse=True)
    tails = sp.lambdify(d, normalizers, "mpmath", cse=True)

    def point(order, tau, kappa):
        dv = order*mp.tanh(order*tau)
        hv = order*mp.sech(order*tau)
        zv = kappa*mp.exp(-tau)
        # Match the manuscript's real incident column V = -Y_m/C_m.
        cm = mp.power(2, order)*mp.gamma(order)/mp.pi
        V = -mp.bessely(order, zv)/cm
        Vt = -mp.diff(lambda shift: mp.bessely(order, zv*mp.exp(-shift)), 0)/cm
        K0, K1, Kt, P1, Pt, T1, Tt = evaluate(dv, hv, zv, V/order, Vt/order)
        if K0 <= 0 or Kt == 0:
            raise AssertionError("invalid curvature clock")
        gamma = kappa**(-order)
        F0, P0, T0 = tails(mp.sign(tau)*order)
        A2 = (P1 - Pt*K1/Kt)/K0
        A3 = (T1 - Tt*K1/Kt)/K0**mp.mpf("1.5")
        return (A2, A3, hv*gamma, P0/F0, T0/F0**mp.mpf("1.5"),
                zv, V/order, Vt/order, Kt/K0)

    def responses(order, tau, kappa):
        A2, A3, norm, g2, g3, *_ = point(order, tau, kappa)
        return A2/norm, A2/(norm*g2), A3/(norm*g3)

    def constants(order):
        base = (3 + (1 + order)**2)/(3 + (1 - order)**2)
        slope = (order + 2)/((order - 1)*(2 - order)*(4 - order))
        return base, slope, ((2 - order)/order)**2

    def trial(order, tau, kappa):
        raw, value2, value3 = responses(order, tau, kappa)
        S = mp.sech(order*tau)
        wave = kappa*mp.exp(-tau)
        scale = S**2 + kappa**(2*order)
        if tau > 0:
            base, slope, ratio = constants(order)
            freq = slope*(wave/S)**2
            errors = (value2 + base - freq, value3 + base - ratio*freq)
        else:
            scale += wave**2
            errors = (value2 - 1, value3 - 1)
        # Regression tolerances for the listed samples, no uniform claim.
        if max(map(abs, errors)) > 1000*scale:
            raise AssertionError(f"endpoint mismatch, m={order}, tau={tau}")
        return raw, value2, value3

    print("Outgoing samples at tau=44. Last two columns include division by g_j.")
    print("m    r/r2     A2/(h gamma)     A2/(h gamma g2)   A3/(h gamma g3)")
    for ms in ("1.25", "1.50", "1.75"):
        order = mp.mpf(ms)
        base, slope, ratio = constants(order)
        root = mp.sqrt(base/slope)
        for label, factor in (("1/2", mp.mpf("0.5")), ("1", 1), ("2", 2),
                              ("r3/r2", 1/mp.sqrt(ratio))):
            kappa = factor*root*mp.exp(44)*mp.sech(44*order)
            row = trial(order, 44, kappa)
            print(f"{ms} {label:<6}" + "".join(f"{mp.nstr(q, 11):>19}" for q in row))
            if label == "1" and (abs(row[1]) > mp.mpf("1e-8") or abs(row[2]) < 1):
                raise AssertionError("quadratic and cubic cancellation not separated")
            if label == "r3/r2" and (abs(row[2]) > mp.mpf("1e-8") or abs(row[1]) < 1):
                raise AssertionError("cubic and quadratic cancellation not separated")

    print("Additional entry/exit tests. Largest r tests the additive error.")
    for ms in ("0.25", "0.75", "1.25", "1.75"):
        order = mp.mpf(ms)
        kappa = mp.exp(-24)
        _, a, b = trial(order, -12, kappa)
        _, c, e = trial(order, 60, kappa)
        rv = kappa*mp.exp(-60)/mp.sech(60*order)
        base, slope, ratio = constants(order)
        error = max(abs(c + base - slope*rv**2),
                    abs(e + base - slope*ratio*rv**2))
        print(f"m={ms} entry max error={mp.nstr(max(abs(a-1), abs(b-1)), 4)}"
              f"  r={mp.nstr(rv, 5)} exit max error={mp.nstr(error, 4)}")

    # For outgoing Kasner use the same coordinate engine with d=m,h=0.
    # This remains well defined at m=1,4, where g_j vanishes.
    largest = mp.mpf(0)
    for ms in ("0.75", "1", "1.5", "2.25", "3", "4", "4.5"):
        order = mp.mpf(ms)
        A2, A3, norm, g2, g3, arg, U, Ut, _ = point(order, 24, mp.mpf("3"))
        F0, _, _, P1, _, T1, _ = evaluate(order, 0, arg, U, Ut)
        base = (3 + (1 + order)**2)/(3 + (1 - order)**2)
        err2 = (A2 - P1/F0)/norm + base*g2
        err3 = (A3 - T1/F0**mp.mpf("1.5"))/norm + base*g3
        largest = max(largest, abs(err2), abs(err3))
    if largest > mp.mpf("1e-10"):
        raise AssertionError(f"free subtraction: {largest}")
    print("Maximum exact free-subtraction sample error, including m=1,4:",
          mp.nstr(largest, 5))

    # Symmetric windows with a fixed incoming argument. The output here
    # uses raw A_j, without division by the tail background.
    for length in (8, 16, 32):
        order = mp.mpf("1.5")
        kappa = mp.exp(-length)/2
        Ai = point(order, -length, kappa)
        Ao = point(order, length, kappa)
        ratios = [Ao[k]/Ai[k] for k in (0, 1)]
        if abs(ratios[0]) >= 1 or ratios[1] >= -8:
            raise AssertionError(f"raw contrast test failed at L={length}")
        print(f"L={length:2d} signed raw ratios:",
              " ".join(mp.nstr(q, 12) for q in ratios))

    # A local derivative at maximal slope costs the proper wave number.
    # In the normalized metric the clock gradient has magnitude |K'/K|.
    order = mp.mpf("1.5")
    previous_error = mp.inf
    for length in (30, 60, 90):
        kappa = mp.exp(-length)
        initial = point(order, mp.log(2*kappa), kappa)
        final = point(order, mp.mpf(length)/10, kappa)
        gradient_i = abs(initial[5]*initial[0]/initial[8])
        gradient_o = final[5]*final[0]/final[8]
        scaled = gradient_o*kappa**mp.mpf("0.25")
        base, _, _ = constants(order)
        leading = -2*order*base*final[3]/(3 + (1-order)**2)
        if abs(leading + mp.mpf(2960)/2197) > mp.mpf('1e-100'):
            raise AssertionError("incorrect signed local gradient coefficient")
        # tau_out=3 is still near the pulse. Test the approach to the
        # asymptote, imposing small absolute tolerance only at the last cut.
        relative = abs(scaled/leading - 1)
        if relative >= previous_error or (length == 90 and relative > mp.mpf("1e-8")):
            raise AssertionError("local gradient regression failed")
        previous_error = relative
        print(f"-log(kappa)={length}, input gradient={mp.nstr(gradient_i, 8)}, "
              f"kappa^(1/4) times signed output gradient={mp.nstr(scaled, 10)}")


def main():
    jets = metric_jet()
    C, gi = curvature(*jets)
    scalars = invariants(jets[0], C, gi)
    print("Vacuum, bivector and phase identities hold exactly.")
    check_finite_formula(scalars)
    print("All three finite-frequency scalar variations agree exactly.")
    check_limits(scalars)
    with mp.workdps(190):
        raw_metric_check(jets)
        bessel_checks(scalars)
    print("All checks passed.")


if __name__ == "__main__":
    main()

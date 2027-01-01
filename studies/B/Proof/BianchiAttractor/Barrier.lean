module
public import BianchiPast.Coordinates

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! The two comparison functions are certified via their signed rates.
The defect D vanishes on the closed plane-wave arcs, including T₃. -/

def rate (q : State) := E q - D q
def mix (q : State) := L q * M q
def combo (q : State) := 6*mix q + q 5*P q
def denom (q : State) := 24 - 47*q 5
def coeff (q : State) := -7 / denom q
def slopeC (q : State) := -329 / (denom q)^2
def outer (q : State) := 6 + P q
def inner (q : State) :=
  outer q + 10000*D q - 9999*q 2^2 + coeff q*combo q - 200000*q 5
def dmix (q : State) := dL q*M q + L q*dM q
def dcombo (q : State) := 6*dmix q + dA q*P q + q 5*dP q
def dinner (q : State) :=
  dP q + 10000*dD q - 9999*(2*q 2*(K q*q 2)) +
    (slopeC q*dA q*combo q + coeff q*dcombo q) - 200000*dA q

def remW (q : State) :=
  -6*E q*mix q - q 5*E q*P q -
    12*P q*(2*M q^2 - 2*q 5*P q - q 5*D q) -
    3*D q*(L q^2+M q^2) - 42*q 5*M q^2 - 3/2*q 5^2*D q - 3*q 5*q 2^2

variable {q : State} {g : ℝ → State}

theorem mix_identity (q : State) :
    dmix q = (4*radial q - q 5 - D q)*mix q +
      (2*P q+D q/2)*(L q^2+M q^2) + 7*q 5*M q^2 := by
  unfold dmix mix dL dM E
  ring

theorem outer_identity (hs : q ∈ space) :
    rate q*outer q - dP q =
      -(7*q 5 + D q)*P q - 9/2*q 5*D q - 2*P q^2 - 3/2*D q^2 - 9*q 2^2 := by
  have he := reducedE hs
  have hr : E q = 2*radial q - q 5 := rfl
  unfold rate outer dP
  linear_combination 6 * he + P q * hr - 6 * defect hs

theorem combo_identity (hs : q ∈ space) :
    rate q * combo q - dcombo q = -denom q*q 5*P q + remW q := by
  have hl : L q^2 = M q^2 + 2*q 5 - 2*q 5*P q - q 5*D q - 4*q 5^2 := by
    unfold P D
    linear_combination circle hs
  unfold combo dcombo
  rw [mix_identity]
  unfold mix rate dA dP denom remW
  unfold E mix
  linear_combination -12*P q * hl

theorem inner_identity (hs : q ∈ space) (hd : denom q ≠ 0) :
    rate q * inner q - dinner q =
      -D q*P q - 9/2*q 5*D q - 2*P q^2 - 3/2*D q^2 +
      coeff q*remW q - slopeC q*q 5*rate q*combo q -
      10000*(2*q 5+D q)*D q + (59991 - 9999*(rate q-2*K q))*q 2^2 := by
  have hc : coeff q * denom q = -7 := div_mul_cancel₀ _ hd
  have ha : dA q = rate q*q 5 := rfl
  have hd' : rate q*D q - dD q = -(2*q 5+D q)*D q + 6*q 2^2 := by
    unfold rate E dD
    ring
  unfold inner dinner
  rw [ha]
  linear_combination outer_identity hs + coeff q * combo_identity hs +
    10000 * hd' - q 5 * P q * hc

lemma outer_deriv (hg : Path g) (t : ℝ) :
    HasDerivAt (fun s => outer (g s)) (dP (g t)) t := (hg.P' t).const_add 6

lemma inner_deriv (hg : Path g) (t : ℝ) (hd : denom (g t) ≠ 0) :
    HasDerivAt (fun s => inner (g s)) (dinner (g t)) t := by
  have hw : HasDerivAt (fun s => combo (g s)) (dcombo (g t)) t := by
    convert! ((((hg.L' t).mul (hg.M' t)).const_mul 6).add
      ((hg.A' t).mul (hg.P' t))) using 1
    unfold dcombo dmix
    ring
  have hdc : HasDerivAt (fun s => denom (g s)) (-47*dA (g t)) t := by
    convert! ((hg.A' t).const_mul 47).const_sub 24 using 1
    ring
  have hc : HasDerivAt (fun s => coeff (g s)) (slopeC (g t)*dA (g t)) t := by
    convert! (hasDerivAt_const t (-7:ℝ)).div hdc hd using 1
    unfold slopeC
    ring
  convert! (((((outer_deriv hg t).add ((hg.D' t).const_mul 10000)).sub
    (((hg.R' t).pow 2).const_mul 9999)).add (hc.mul hw)).sub
      ((hg.A' t).const_mul 200000)) using 1
  unfold dinner
  ring

end BianchiAttractor


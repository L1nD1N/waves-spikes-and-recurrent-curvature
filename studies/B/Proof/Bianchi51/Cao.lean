module
public import Bianchi51.Contact

@[expose] public section
noncomputable section
namespace Bianchi51.Cao
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set Filter MeasureTheory
open scoped Topology

/-! J. Cao, Paper III, §§2–3. The coordinates here are (P,H,x,y,ν,A).
Time increases towards the past in both systems. -/

def D (q : State) := q 0 + q 1
def Q (q : State) := 2 * (q 0^2 + q 1^2/3 + q 2^2 + q 3^2)
def R (q : State) := 2 - Q q

/-- The two vacuum constraints (2.1). -/
def M : Set State := {q | D q*q 5 - q 2*q 4 = 0 ∧ Q q/2 + q 4^2 + 4*q 5^2 - 1 = 0}

def interiorData : Set State := {q | q ∈ M ∧ q 3*q 5 ≠ 0}

/-- The ambient polynomial vector field (2.2). -/
def flowField (q : State) : State :=
  ![R q*q 0 - 3*q 3^2 + 2*q 4^2 + 6*q 5^2,
    R q*q 1 + 3*q 3^2 - 6*q 2^2 + 6*q 4^2 - 6*q 5^2,
    (R q + 2*q 1)*q 2 + 8*q 4*q 5,
    (R q + 3*q 0 - q 1)*q 3,
    -(Q q + 2*D q)*q 4 - 6*q 2*q 5,
    -(Q q + 2*q 0)*q 5]

def Solution (f : ℝ → State) := ∀ s, f s ∈ M ∧ HasDerivAt f (flowField (f s)) s

def toLU (q : State) : State := ![D q,-2*q 0,-q 3,-q 2,q 4,2*q 5]
def fromLU (z : State) : State := ![-z 1/2,z 0 + z 1/2,-z 3,-z 2,z 4,z 5/2]

@[simp] theorem from_to (q : State) : fromLU (toLU q) = q := by
  funext i
  fin_cases i <;> simp [toLU,fromLU,D]
  ring

@[simp] theorem to_from (z : State) : toLU (fromLU z) = z := by
  funext i
  fin_cases i <;> simp [toLU,fromLU,D] <;> ring

theorem continuous_fromLU : Continuous fromLU := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [fromLU] <;> fun_prop

theorem constraint_iff (q : State) : toLU q ∈ space ↔ q ∈ M := by
  simp [space,gauss,codazzi,toLU,M,D,Q]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem field_match (z : State) : fromLU (rhs z) = flowField (fromLU z) := by
  funext i
  fin_cases i <;> simp [fromLU,rhs,second,shearSq,flowField,D,R,Q] <;> ring_nf
  simp

theorem solution_of_LU {g : ℝ → State} (h : LUOrbit g) : Solution (fromLU ∘ g) := by
  intro s
  obtain ⟨hc,hd,_⟩ := h s
  refine ⟨(constraint_iff _).mp (by simpa using (allowed_iff _).mp hc), ?_⟩
  rw [Function.comp_apply,← field_match]
  have hh := hasDerivAt_pi.mp hd
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hh 1).neg.div_const 2
  · exact (hh 0).add ((hh 1).div_const 2)
  · exact (hh 3).neg
  · exact (hh 2).neg
  · exact hh 4
  · exact (hh 5).div_const 2

def K : Set State := {q | q ∈ M ∧ q 2 = 0 ∧ q 3 = 0 ∧ q 4 = 0 ∧ q 5 = 0}

/-- Kasner parametrization (2.8), embedded in the full state space. -/
def k (t : ℝ) : State :=
  ![(t^2 - 2*t - 2)/(2*(1+t+t^2)), -3*t*(t+2)/(2*(1+t+t^2)), 0,0,0,0]

def K0 := k ((15 + Real.sqrt 285)/10)

theorem k_mem (t : ℝ) : k t ∈ K := by
  have hd : 0 < 1+t+t^2 := by nlinarith [sq_nonneg (t+1/2)]
  simp [K,k,M,D,Q]
  field_simp
  ring

theorem kasner_iff (q : State) : toLU q ∈ kasnerCircle ↔ q ∈ K := by
  change ((toLU q ∈ space ∧ toLU q 5 = 0 ∧ toLU q 4 = 0) ∧
    toLU q 2 = 0 ∧ toLU q 3 = 0) ↔ _
  rw [constraint_iff]
  simp [toLU,K]
  tauto

/-- The past limit set of a single orbit in the original coordinates. -/
def alpha (f : ℝ → State) : Set State :=
  {p | ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (f ∘ s) atTop (𝓝 p)}

theorem mem_alpha {g : ℝ → State} {p : State} (hp : p ∈ omegaSet g) :
    fromLU p ∈ alpha (fromLU ∘ g) := by
  change MapClusterPt p atTop g at hp
  obtain ⟨s,h₁,h₂⟩ := (hp.continuousAt_comp continuous_fromLU.continuousAt).exists_seq_tendsto
  exact ⟨s,h₂,h₁⟩

/-- The first existence question on p. 33, with K₀ from (3.7).
Every neighborhood contains a second Kasner limit point of this same solution. -/
theorem nonisolated_contact :
    ∃ f : ℝ → State, Solution f ∧ (∀ s, f s ∈ interiorData) ∧ K0 ∈ alpha f ∩ K ∧
      ∀ U ∈ 𝓝 K0, ∃ p ∈ U, p ≠ K0 ∧ p ∈ alpha f ∩ K := by
  have hpos : 0 < volume positiveData :=
    data_open.measure_pos volume ⟨fun _ => 1, show (0 : ℝ) < 1 from zero_lt_one⟩
  obtain ⟨y,hy,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae kasner_contact)
  have ho : LUOrbit (orbit y) := (equations_match _).mpr (orbit_path y)
  obtain ⟨hsub,hnear⟩ := h (show 0 ≤ y 3 from (show 0 < y 3 from hy).le)
    (orbit y) (orbit_zero y) ho
  have hk : K0 ∈ K := k_mem _
  have hp := (kasner_iff _).mpr hk
  have hs := solution_of_LU ho
  refine ⟨_,hs,fun s => ⟨(hs s).1,?_⟩,⟨?_,hk⟩,fun U hU => ?_⟩
  · obtain ⟨_,hA,hy'⟩ := Free.sector (⟨y,hy⟩ : Data) s
    exact mul_ne_zero (neg_ne_zero.mpr hy'.ne') (div_ne_zero hA.ne' two_ne_zero)
  · simpa using mem_alpha (hsub (Or.inl hp))
  · have hu : fromLU ⁻¹' U ∈ 𝓝 (toLU K0) := continuous_fromLU.continuousAt (by simpa)
    obtain ⟨q,hq,hne,hkc,hlim⟩ := hnear _ hp _ hu
    exact ⟨fromLU q,hq,fun he => hne (by rw [← he,to_from]),mem_alpha hlim,
      (kasner_iff _).mp (by simpa using hkc)⟩

end Bianchi51.Cao

module
public import Bianchi51.Common

@[expose] public section
noncomputable section
namespace Bianchi51.HHW
open BianchiZero (State space gauss codazzi)
open BianchiAttractor Set Filter
open scoped Topology

/-! Change of coordinates for the vacuum boundary of Hewitt, Horwood and
Wainwright, arXiv:gr-qc/0211071, §§2 and 5. The dictionary of Lappicy and
Uggla, arXiv:2410.10375v3, footnote 12, is composed with the independent
R₁ sign symmetry in (12). HHW time runs forward, LU time runs backward. -/

/-- The six entries of HHW (2.1), in order Σ₊, Σ₋, Σ₂, Σ×, N₋, A. -/
def state (u v w s n a : ℝ) : State := ![u,v,w,s,n,a]

/-- HHW (2.2). -/
def g (y : State) := (y 0 + Real.sqrt 3*y 1)*y 5 - y 3*y 4

/-- HHW (2.11). -/
def sigmaSq (y : State) := y 0^2 + y 1^2 + y 2^2 + y 3^2

/-- HHW (2.10). -/
def omega (y : State) := 1 - sigmaSq y - y 4^2 - 4*y 5^2

/-- HHW (2.9) on the vacuum boundary. -/
def q (y : State) := 2*sigmaSq y

/-- HHW (2.8) in forward time, with the vacuum expression for q. -/
def field (y : State) : State :=
  ![(q y - 2)*y 0 + 3*y 2^2 - 2*y 4^2 - 6*y 5^2,
    (q y - 2)*y 1 - Real.sqrt 3*y 2^2 + 2*Real.sqrt 3*y 3^2 -
      2*Real.sqrt 3*y 4^2 + 2*Real.sqrt 3*y 5^2,
    (q y - 3*y 0 + Real.sqrt 3*y 1 - 2)*y 2,
    (q y - 2*Real.sqrt 3*y 1 - 2)*y 3 - 8*y 4*y 5,
    (q y + 2*y 0 + 2*Real.sqrt 3*y 1)*y 4 + 6*y 3*y 5,
    (q y + 2*y 0)*y 5]

def Vacuum (y : State) : Prop := omega y = 0 ∧ g y = 0

/-- Output order Σ₁, Σ₃, R₁, R₃, N₋, A. R₁ = Σ₂ after the sign symmetry. -/
def L (y : State) : State :=
  ![y 0 + Real.sqrt 3*y 1, -2*y 0, y 2, -y 3, y 4, 2*y 5]

/-- The extra sign choice is an involutive symmetry of the polynomial
field, including at the invariant face R₁ = 0. -/
def flipR1 (z : State) : State := ![z 0, z 1, -z 2, z 3, z 4, z 5]

theorem flipR1_symmetry (z : State) :
    flipR1 (flipR1 z) = z ∧ (flipR1 z ∈ space ↔ z ∈ space) ∧
    BianchiZero.field (flipR1 z) = flipR1 (BianchiZero.field z) := by
  refine ⟨?_,?_,?_⟩
  · ext j
    fin_cases j <;> simp [flipR1]
  · simp [space,gauss,codazzi,flipR1]
  · ext j
    fin_cases j <;> simp [BianchiZero.field,BianchiZero.radial,flipR1]

/-- Before applying the R₁ symmetry the dictionary has both minus signs,
as in footnote 12 of Lappicy and Uggla. -/
theorem raw_dictionary (u v w s n a : ℝ) :
    L (state u v w s n a) = flipR1 ![u + Real.sqrt 3*v, -2*u, -w, -s, n, 2*a] := by
  simp [L,state,flipR1]

def invL (z : State) : State :=
  state (-z 1/2) ((z 0 + z 1/2)/Real.sqrt 3) (z 2) (-z 3) (z 4) (z 5/2)

theorem dictionary (u v w s n a : ℝ) :
    L (state u v w s n a) = ![u + Real.sqrt 3*v, -2*u, w, -s, n, 2*a] := rfl

@[simp] theorem invL_L (y : State) : invL (L y) = y := by
  ext j
  fin_cases j <;> simp [invL,L,state]
  field_simp
  ring

@[simp] theorem L_invL (z : State) : L (invL z) = z := by
  ext j
  fin_cases j <;> simp [invL,L,state] <;> field_simp
  ring

/-- A linear homeomorphism of the two ambient coordinate spaces. -/
def coordinates : State ≃L[ℝ] State := LinearEquiv.toContinuousLinearEquiv
  { toFun := L
    invFun := invL
    left_inv := invL_L
    right_inv := L_invL
    map_add' := by
      intro y z
      ext j
      fin_cases j <;> simp [L] <;> ring
    map_smul' := by
      intro c y
      ext j
      fin_cases j <;> simp [L] <;> ring }

theorem second_L (y : State) : second (L y) = y 0 - Real.sqrt 3*y 1 := by
  simp [second,L]
  ring

theorem shearSq_L (y : State) : shearSq (L y) = sigmaSq y := by
  rw [shearSq,second_L]
  simp [L,sigmaSq]
  linear_combination (y 1^2 / 3) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

theorem gauss_L (y : State) : gauss (L y) = -3*omega y := by
  simp [gauss,L,omega,sigmaSq]
  linear_combination y 1^2 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

theorem codazzi_L (y : State) : codazzi (L y) = 2*g y := by
  simp [codazzi,L,g]
  ring

theorem space_iff (y : State) : L y ∈ space ↔ Vacuum y := by
  simp [space,gauss_L,codazzi_L,Vacuum]

theorem allowed_L (y : State) : allowed (L y) ↔ Vacuum y :=
  (allowed_iff _).trans (space_iff y)

/-- The closed sign sector of HHW (2.16), including both zero faces. -/
theorem sector_iff (y : State) :
    (allowed (L y) ∧ 0 ≤ L y 2 ∧ 0 ≤ L y 5) ↔
    Vacuum y ∧ 0 ≤ y 2 ∧ 0 ≤ y 5 := by
  rw [allowed_L]
  simp [L]

theorem initial_iff (y : State) :
    (allowed (L y) ∧ 0 < L y 5 ∧ 0 ≤ L y 2) ↔
    Vacuum y ∧ 0 < y 5 ∧ 0 ≤ y 2 := by
  rw [allowed_L]
  simp [L]

/-- The unreduced LU shear expression agrees with the pushforward on all
of ℝ⁶ when the vacuum formula for q is used in the HHW polynomial. -/
theorem L_field_rhs (y : State) : L (field y) = -rhs (L y) := by
  ext j
  fin_cases j <;> simp only [rhs,second_L,shearSq_L] <;> simp [L,field,q]
  · linear_combination (-y 2^2 + 2*y 3^2 - 2*y 4^2 + 2*y 5^2) *
      Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  all_goals ring

/-- BianchiZero.field replaces 1 − Σ² by N₋² + A². The discrepancy
away from the vacuum shell is a scalar multiple of the state. -/
theorem field_residual (y : State) :
    L (field y) = -BianchiZero.field (L y) - (2*omega y) • L y := by
  rw [L_field_rhs]
  ext j
  fin_cases j <;> simp only [rhs,second_L,shearSq_L] <;>
    simp [BianchiZero.field,BianchiZero.radial,L,omega] <;> ring

/-- The coordinate conjugacy with reversed time needs only Ω = 0. -/
theorem L_field {y : State} (h : omega y = 0) :
    L (field y) = -BianchiZero.field (L y) := by
  rw [field_residual,h,mul_zero,zero_smul,sub_zero]

/-- HHW (2.8) on the vacuum constraint surface, with unrestricted signs. -/
def Solution (f : ℝ → State) : Prop :=
  ∀ t, Vacuum (f t) ∧ HasDerivAt f (field (f t)) t

private theorem reverse_deriv {f : ℝ → State} {u : State} {t : ℝ}
    (e : State ≃L[ℝ] State) (h : HasDerivAt f u (-t)) :
    HasDerivAt (fun s => e (f (-s))) (-(e u)) t := by
  have hd : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have hc := e.hasFDerivAt.comp_hasDerivAt t (h.scomp t hd)
  simpa only [neg_one_smul,ContinuousLinearEquiv.coe_coe,map_neg,Function.comp_def] using hc

/-- Time origins agree at zero. This also checks the redundant diagonal
shear equation through BianchiAttractor.equations_match. -/
theorem solution_iff (f : ℝ → State) :
    Solution f ↔ LUOrbit (fun t => L (f (-t))) := by
  rw [equations_match]
  constructor
  · intro h
    refine ⟨?_,fun t => (space_iff _).mpr (h (-t)).1⟩
    intro t
    have hd := reverse_deriv coordinates (h (-t)).2
    change HasDerivAt (fun s => L (f (-s))) (-L (field (f (-t)))) t at hd
    rw [L_field (h (-t)).1.1,neg_neg] at hd
    exact hd
  · intro h t
    have hv : Vacuum (f t) := by
      apply (space_iff _).mp
      simpa only [neg_neg] using h.stays (-t)
    refine ⟨hv,?_⟩
    have hd := reverse_deriv coordinates.symm (h.ode (-t))
    change HasDerivAt (fun s => invL (L (f (- -s))))
      (-invL (BianchiZero.field (L (f (- -t))))) t at hd
    have he : BianchiZero.field (L (f t)) = L (-field (f t)) := by
      change _ = coordinates (-field (f t))
      rw [map_neg]
      change _ = -L (field (f t))
      rw [L_field hv.1,neg_neg]
    simpa only [neg_neg,he,invL_L] using hd

/-- HHW cluster points at minus infinity are exactly LU cluster points at
plus infinity in the transformed coordinates. -/
theorem cluster_iff (f : ℝ → State) (y : State) :
    MapClusterPt y atBot f ↔ MapClusterPt (L y) atTop (fun t => L (f (-t))) := by
  constructor
  · intro h
    apply MapClusterPt.of_comp tendsto_neg_atBot_atTop
    have hc := h.continuousAt_comp coordinates.continuous.continuousAt
    change MapClusterPt (L y) atBot (fun t => L (f t)) at hc
    simpa only [Function.comp_def,neg_neg] using hc
  · intro h
    apply MapClusterPt.of_comp tendsto_neg_atTop_atBot
    have hc := h.continuousAt_comp coordinates.symm.continuous.continuousAt
    change MapClusterPt (invL (L y)) atTop (fun t => invL (L (f (-t)))) at hc
    simpa only [invL_L,Function.comp_def] using hc

/-! Direct HHW state loci in the original coordinates. -/

/-- Kasner equilibria, HHW §3.7. -/
def kasner : Set State :=
  {y | y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 ∧ y 0^2 + y 1^2 = 1}

/-- Curvature transitions, HHW (5.1). -/
def sN : Set State :=
  {y | y 2 = 0 ∧ y 3 = 0 ∧ y 5 = 0 ∧ y 0^2 + y 1^2 + y 4^2 = 1 ∧ y 4 ≠ 0}

/-- Frame transitions with Σ₂ = 0, HHW (5.2). -/
def sCross : Set State :=
  {y | y 2 = 0 ∧ y 4 = 0 ∧ y 5 = 0 ∧ y 0^2 + y 1^2 + y 3^2 = 1 ∧ y 3 ≠ 0}

/-- Frame transitions with Σ× = 0, HHW (5.3). -/
def sTwo : Set State :=
  {y | y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 ∧ y 0^2 + y 1^2 + y 2^2 = 1 ∧ 0 < y 2}

/-- Exactly the union on the right of HHW (5.6). -/
def target := sN ∪ sCross ∪ sTwo ∪ kasner

private theorem face {y : State} (ha : y 5 = 0) (hs : y 3 = 0 ∨ y 4 = 0) :
    L y ∈ space ↔ y 0^2 + y 1^2 + y 2^2 + y 3^2 + y 4^2 = 1 := by
  have hg : g y = 0 := by
    rcases hs with h|h <;> simp [g,ha,h]
  simp only [space_iff,Vacuum,hg,eq_self,and_true,omega,sigmaSq,ha]
  constructor <;> intro h <;> linarith

private theorem l2 (y : State) : L y 2 = y 2 := rfl
private theorem l3 (y : State) : L y 3 = 0 ↔ y 3 = 0 := by simp [L]
private theorem l4 (y : State) : L y 4 = y 4 := rfl
private theorem l5 (y : State) : L y 5 = 0 ↔ y 5 = 0 := by simp [L]

theorem kasner_iff (y : State) : L y ∈ kasnerCircle ↔ y ∈ kasner := by
  simp only [kasnerCircle,typeI,kasner,mem_ofPred_eq,l2,l3,l4,l5]
  constructor
  · rintro ⟨⟨hs,ha,hn⟩,hw,hc⟩
    exact ⟨hw,hc,hn,ha,by simpa [hw,hc,hn] using (face ha (.inl hc)).mp hs⟩
  · rintro ⟨hw,hc,hn,ha,he⟩
    exact ⟨⟨(face ha (.inl hc)).mpr (by simp [hw,hc,hn,he]),ha,hn⟩,hw,hc⟩

theorem sN_iff (y : State) : L y ∈ curvatureN ↔ y ∈ sN := by
  simp only [curvatureN,typeII,sN,mem_ofPred_eq,ne_eq,l2,l3,l4,l5]
  constructor
  · rintro ⟨⟨hs,ha,hc,hn⟩,hw⟩
    exact ⟨hw,hc,ha,by simpa [hw,hc] using (face ha (.inl hc)).mp hs,hn⟩
  · rintro ⟨hw,hc,ha,he,hn⟩
    exact ⟨⟨(face ha (.inl hc)).mpr (by simp [hw,hc,he]),ha,hc,hn⟩,hw⟩

theorem sCross_iff (y : State) : L y ∈ frameR3 ↔ y ∈ sCross := by
  simp only [frameR3,typeI,sCross,mem_ofPred_eq,ne_eq,l2,l3,l4,l5]
  constructor
  · rintro ⟨⟨hs,ha,hn⟩,hw,hc⟩
    exact ⟨hw,hn,ha,by simpa [hw,hn] using (face ha (.inr hn)).mp hs,hc⟩
  · rintro ⟨hw,hn,ha,he,hc⟩
    exact ⟨⟨(face ha (.inr hn)).mpr (by simp [hw,hn,he]),ha,hn⟩,hw,hc⟩

theorem sTwo_iff (y : State) : L y ∈ frameR1 ↔ y ∈ sTwo := by
  simp only [frameR1,typeI,sTwo,mem_ofPred_eq,l2,l3,l4,l5]
  constructor
  · rintro ⟨⟨hs,ha,hn⟩,hw,hc⟩
    exact ⟨hc,hn,ha,by simpa [hc,hn] using (face ha (.inl hc)).mp hs,hw⟩
  · rintro ⟨hc,hn,ha,he,hw⟩
    exact ⟨⟨(face ha (.inl hc)).mpr (by simp [hc,hn,he]),ha,hn⟩,hw,hc⟩

theorem target_iff (y : State) : L y ∈ Bianchi32.singles ↔ y ∈ target := by
  simp only [Bianchi32.singles,target,mem_union,kasner_iff,sN_iff,sCross_iff,sTwo_iff]
  tauto

theorem target_image : L '' target = Bianchi32.singles := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (target_iff y).mpr hy
  · intro hz
    exact ⟨invL z,(target_iff _).mp (by rwa [L_invL]),L_invL z⟩

/-- The nonnegative diagnostic following HHW (5.6). -/
def delta (y : State) := (y 4*y 2)^2 + (y 2*y 3)^2 + (y 3*y 4)^2

theorem target_delta (y : State) :
    y ∈ target ↔ Vacuum y ∧ 0 ≤ y 2 ∧ y 5 = 0 ∧ delta y = 0 := by
  rw [←target_iff,Bianchi32.singles_exact]
  simp only [mem_ofPred_eq,space_iff,l2,l5,l4,delta,
    show L y 3 = -y 3 from rfl, mul_neg,neg_mul,neg_eq_zero]
  have he : (y 2*y 3 = 0 ∧ y 2*y 4 = 0 ∧ y 3*y 4 = 0) ↔
      (y 4*y 2)^2 + (y 2*y 3)^2 + (y 3*y 4)^2 = 0 := by
    rw [mul_comm (y 4) (y 2)]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      simp [h₁,h₂,h₃]
    · intro h
      refine ⟨?_,?_,?_⟩ <;> apply eq_zero_of_pow_eq_zero (n := 2) <;>
        linarith only [h,sq_nonneg (y 2*y 3),sq_nonneg (y 2*y 4),sq_nonneg (y 3*y 4)]
  rw [he]

/-! Transfer of the exact full-volume quantifier used in Bianchi51. The
four-dimensional chart is the original chart followed by invL. -/

open Bianchi32 MeasureTheory

def initialSector : Set State := {y | Vacuum y ∧ 0 < y 5 ∧ 0 ≤ y 2}

def pastFrom (G : Set State) : Set State :=
  {y | ∃ f : ℝ → State, f 0 ∈ initialSector ∩ G ∧ Solution f ∧ MapClusterPt y atBot f}

def essentialHHW : Set State :=
  ⋂ G : Set State, ⋂ (_ : volume {x : Vec | x ∈ luData ∧ invL (stateOf x) ∉ G} = 0),
    closure (pastFrom G)

private def converted (G : Set State) : Set InitialState := {d | invL d.val ∈ G}

private theorem converted_onto (D : Set InitialState) :
    ∃ G : Set State, converted G = D := by
  refine ⟨(fun d : InitialState => invL d.val) '' D, ?_⟩
  ext d
  constructor
  · rintro ⟨e,he,h⟩
    have hu : e = d := Subtype.ext (by simpa only [L_invL] using congrArg L h)
    exact hu ▸ he
  · intro hd
    exact ⟨d,hd,rfl⟩

private theorem chart_set (G : Set State) :
    {x : Vec | x ∈ luData ∧ invL (stateOf x) ∉ G} =
    {x : Vec | x ∈ luData ∧ stateOf x ∉ Subtype.val '' converted G} := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    refine ⟨hx,?_⟩
    rintro ⟨d,hd,he⟩
    apply hn
    rw [←he]
    exact hd
  · rintro ⟨hx,hn⟩
    exact ⟨hx,fun h => hn ⟨⟨stateOf x,lu_chart.mapsTo hx⟩,h,rfl⟩⟩

private theorem past_iff (G : Set State) (y : State) :
    L y ∈ limitsFrom (converted G) ↔ y ∈ pastFrom G := by
  constructor
  · rintro ⟨d,hd,f,h₀,hf,hc⟩
    let u (t : ℝ) := invL (f (-t))
    have hu : (fun t => L (u (-t))) = f := by funext t; simp [u]
    have hi : invL d.val ∈ initialSector := by
      apply (initial_iff _).mp
      rw [L_invL]
      exact d.property
    refine ⟨u,?_,(solution_iff u).mpr (by rwa [hu]),(cluster_iff u y).mpr (by rwa [hu])⟩
    simpa only [u,neg_zero,h₀] using (show invL d.val ∈ initialSector ∩ G from ⟨hi,hd⟩)
  · rintro ⟨f,⟨hi,hg⟩,hf,hc⟩
    let d : InitialState := ⟨L (f 0),(initial_iff _).mpr hi⟩
    have hd : d ∈ converted G := by
      change invL (L (f 0)) ∈ G
      rwa [invL_L]
    exact ⟨d,hd,_,by simp [d],(solution_iff f).mp hf,(cluster_iff f y).mp hc⟩

theorem chart_bijOn : BijOn (fun x => invL (stateOf x)) luData initialSector := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply (initial_iff _).mp
    rw [L_invL]
    exact lu_chart.mapsTo hx
  · intro x hx z hz he
    apply lu_chart.injOn hx hz
    simpa only [L_invL] using congrArg L he
  · intro y hy
    obtain ⟨x,hx,he⟩ := lu_chart.surjOn ((initial_iff _).mpr hy)
    exact ⟨x,hx,by simp only [he,invL_L]⟩

private theorem past_closure_iff (G : Set State) (y : State) :
    L y ∈ closure (limitsFrom (converted G)) ↔ y ∈ closure (pastFrom G) := by
  have he : coordinates.toHomeomorph ⁻¹' limitsFrom (converted G) = pastFrom G :=
    Set.ext (past_iff G)
  change y ∈ coordinates.toHomeomorph ⁻¹' closure (limitsFrom (converted G)) ↔ _
  rw [Homeomorph.preimage_closure,he]

/-- Equality of membership predicates, without any saturation input. -/
theorem essential_iff (y : State) : L y ∈ Bianchi51.essential ↔ y ∈ essentialHHW := by
  simp only [Bianchi51.essential,essentialHHW,mem_iInter]
  constructor
  · intro h G hG
    rw [chart_set] at hG
    exact (past_closure_iff G y).mp (h _ hG)
  · intro h D hD
    obtain ⟨G,rfl⟩ := converted_onto D
    rw [←chart_set] at hD
    exact (past_closure_iff G y).mpr (h _ hD)

/-- The vacuum, four-volume interpretation of HHW (5.6) follows from
the essential-set equality in the project coordinates. -/
theorem transfer (h : Bianchi51.essential = Bianchi32.singles) :
    essentialHHW = target := by
  ext y
  rw [←essential_iff,h,target_iff]

end Bianchi51.HHW

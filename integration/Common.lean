module
public import Transition
public import Repeated
public import Nonlinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Consumer results for the four manuscripts. These compare the actual
interfaces without identifying a linear solution with an exact deformation. -/

@[expose] public section
noncomputable section
namespace Common
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Filter MeasureTheory
open Nonlinear
open scoped Topology

/-- The four field equations used in Part C on the areal line at a fixed label. -/
def layer (f : Ehlers.Profile) (θ t : ℝ) : Layer.Point :=
  let p := (t, θ)
  ⟨Joint.X f p, Joint.Y f p, Joint.Z f p, Joint.W f p, Joint.N f p, (f p).c,
   Joint.spatial (Joint.Y f) p, Joint.spatial (Joint.Z f) p⟩

theorem layer_of_solution {f : Ehlers.Profile} {p : Ehlers.Domain}
    (h : Ehlers.SolutionAt f p) : Layer.Jet (layer f p.2) p.1 := by
  have r := Joint.rates h
  have hl : HasDerivAt (fun t => (f (t,p.2)).l) (Joint.N f p/2-1) p.1 := by
    have d := h.2.1
    rw [show (0:ℝ) = p.1 - p.1 by ring] at d
    simpa [Function.comp_def,Ehlers.timeLine,Joint.N] using
      d.comp (h := fun t => t - p.1) p.1 ((hasDerivAt_id' p.1).sub_const p.1)
  constructor
  · apply r.dx.congr_deriv
    simp only [layer, Joint.errX, Joint.E]
    ring
  · apply r.dw.congr_deriv
    simp only [layer, Joint.E]
  · apply r.dn.congr_deriv
    simp only [layer, Joint.errN, Joint.S]
    ring
  · apply hl.exp.congr_deriv
    simp only [layer, Ehlers.Fields.c]
    ring

/-- In particular the Layer equations hold at every point of the exact strip
of Part D. No statement about membership in a special open ball is involved. -/
theorem exact_layer (x : Bianchi32.Data) (ε : ℝ) {p : Ehlers.Domain}
    (hp : p ∈ seedStrip x) :
    Layer.Jet (layer (fun z => Ehlers.transfer ε (seedProfile x z)) p.2) p.1 :=
  layer_of_solution ((exact_solution x ε).2.1 p hp)

open Transition.InteriorSeed

/-- Choose one orientation for the sequence, by the limiting signed center.
The reflection changes both b and n and preserves both constraints. -/
def face (q z : State) : VI :=
  if q = Repeated.visitCenter then Repeated.vi z else Repeated.vi (Bianchi51.flip z)

theorem face_interior {z : State} (q : State) (h : Repeated.Interior (Repeated.vi z)) :
    Repeated.Interior (face q z) := by
  unfold face
  split
  · exact h
  · refine ⟨?_,?_,h.r,h.a⟩
    · simpa [VI.G,VI.z,Repeated.vi,Bianchi51.flip] using h.G
    · simpa [VI.momentum,Repeated.vi,Bianchi51.flip] using h.J

theorem limit_center {q : State}
    (h : q = Repeated.visitCenter ∨ q = Bianchi51.flip Repeated.visitCenter) :
    (face q q).n = nRef (3/2) ∧ budget (3/2) (face q q) = 0 := by
  have hh : nRef (3/2) = 12 * Real.sqrt 3 / 25 := by
    have hpos : 0 < Real.sqrt 3 := by positivity
    unfold nRef dRef VI.rho
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [hh]
  unfold face
  split
  · rename_i he
    rw [he]
    norm_num [budget,Repeated.vi,Repeated.visitCenter,dRef]
  · rename_i hn
    rw [h.resolve_left hn]
    norm_num [budget,Repeated.vi,Repeated.visitCenter,Bianchi51.flip,dRef]

/-- On the very returns of B and D the central algebraic hypotheses of A
hold with m = 3/2. This only matches the center and the vanishing budget.
Part A's choice of window, clock and incident wave is still separate. -/
def AtCenter (x : Bianchi32.Data) (T : ℕ → ℝ) (q : State) : Prop :=
  (∀ᶠ j in atTop, Centered (3/2) (face q (orbit x.val (T j)))) ∧
  Tendsto (fun j => budget (3/2) (face q (orbit x.val (T j)))) atTop (𝓝 0)

theorem center_of_returns {x : Bianchi32.Data} {T : ℕ → ℝ} {q : State}
    (r : Repeated.Returns x.val T q) : AtCenter x T q := by
  have cn : Continuous (fun z => (face q z).n) := by
    by_cases h : q = Repeated.visitCenter
    · simp [face,h,Repeated.vi]
      fun_prop
    · simp [face,h,Repeated.vi,Bianchi51.flip]
      fun_prop
  have cb : Continuous (fun z => budget (3/2) (face q z)) := by
    by_cases h : q = Repeated.visitCenter
    · simp [face,h,budget,Repeated.vi]
      fun_prop
    · simp [face,h,budget,Repeated.vi,Bianchi51.flip]
      fun_prop
  obtain ⟨hn,hb⟩ := limit_center r.center
  have ne : nRef (3/2)/2 < (face q q).n := by
    rw [hn]
    exact half_lt_self (nRef_pos (by norm_num))
  refine ⟨?_,?_⟩
  · filter_upwards [((cn.tendsto q).comp r.approach).eventually (lt_mem_nhds ne)] with j hj
    have hh := face_interior q (Repeated.interior r.positive (T j))
    refine ⟨hh.G,hh.J,?_,hh.a.le,le_of_lt hj⟩
    unfold face
    split <;> exact r.cut j
  · have hb' := (cb.tendsto q).comp r.approach
    rw [hb] at hb'
    exact hb'


/-- Part A's all-frequency estimate applies on sufficiently late members
for every fixed admissible length. Both the constructed and prescribed
versions retain their individual window clocks. -/
def Passages (x : Bianchi32.Data) (T : ℕ → ℝ) (q : State) : Prop :=
  ∃ b : ℝ → Transition.Shear.Frame, Transition.Joint.Basis (3/2) b ∧
    ∀ ε > (0:ℝ), ∃ L₀ ≥ 0, ∀ L ≥ L₀, ∀ᶠ j in atTop,
      let z := face q (orbit x.val (T j))
      (∃ A R, Transition.Passage.Window (3/2) L ε b z A R) ∧
      (∀ A, Transition.Passage.Visit (3/2) z A → Transition.Clock.Evolution L A →
        ∃ R, Transition.Passage.Window (3/2) L ε b z A R)

theorem passages_of_returns {x : Bianchi32.Data} {T : ℕ → ℝ} {q : State}
    (r : Repeated.Returns x.val T q) : Passages x T q := by
  obtain ⟨hc,hz⟩ := center_of_returns r
  obtain ⟨b,hb,h⟩ := Transition.Passage.one_transition (by norm_num : (0:ℝ) < 3/2)
  refine ⟨b,hb,?_⟩
  intro ε he
  obtain ⟨L₀,h₀,w⟩ := h ε he
  refine ⟨L₀,h₀,?_⟩
  intro L hL
  obtain ⟨σ,hσ,_,build,restrict⟩ := w L hL
  filter_upwards [hc,hz.eventually (gt_mem_nhds hσ)] with j hj hbudget
  have hi := face_interior q (Repeated.interior r.positive (T j))
  exact ⟨build _ ⟨hj,hi.r,hi.a,le_of_lt hbudget⟩,
    fun A hv hA => restrict _ A hv (le_of_lt hbudget) hA⟩

/-- The order of the frequency, observation points, input vector and solution
is the one from Part B. The point sequence can depend on the background. -/
def Readings (x : Bianchi32.Data) (T : ℕ → ℝ) : Prop :=
  ∀ k : ℝ, k ≠ 0 → ∀ s : ℝ, ∀ u : ℕ → ℝ, ∀ᵐ v : Repeated.Wave ∂volume,
    ∃ m : ℝ → Mode ℂ, Repeated.Physical x.val k s v m ∧ Repeated.Signals x.val k T m ∧
      Repeated.Grows T (fun j => ‖(Repeated.state x.val (T j)).augment
        (freq k) (m (T j))‖) ∧
      Repeated.PointGrows T (fun j => ‖Repeated.realPair x.val k m (T j) (u j)‖)

theorem readings_of_returns {x : Bianchi32.Data} {T : ℕ → ℝ} {q : State}
    (r : Repeated.Returns x.val T q) : Readings x T := by
  intro k hk s u
  filter_upwards [r.augmented hk s,r.at_events hk s u] with v hv hu
  obtain ⟨m,hm,ho,ha⟩ := hv
  exact ⟨m,hm,ho,ha,hu m hm⟩


/-- The measured physical curvature in the fixed group chart. -/
def K (x : Bianchi32.Data) (ε h t ξ : ℝ) : ℝ :=
  (Wedge.physical x ε h t ξ).1

theorem finite_time {x : Bianchi32.Data} {y : ℕ → Bianchi32.Data}
    (hy : Tendsto y atTop (𝓝 x)) {e : ℕ → ℝ} {ε : ℝ} (he : Tendsto e atTop (𝓝 ε))
    {g : ℕ → ℝ} {h : ℝ} (hg : Tendsto g atTop (𝓝 h)) (t ξ : ℝ) :
    Tendsto (fun n => K (y n) (e n) (g n) t ξ) atTop (𝓝 (K x ε h t ξ)) := by
  have hval := (continuous_subtype_val.tendsto x).comp hy
  have ho : Tendsto (fun n => orbit (y n).val t) atTop (𝓝 (orbit x.val t)) :=
    (continuous_orbit t).tendsto x.val |>.comp hval
  have ht : Continuous (fun z : BianchiAttractor.Vec =>
      ∫ u in (0:ℝ)..t, -2 * (1 + orbit z u 0)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z u => -2 * (1 + orbit z u 0))
      ((show Continuous (fun q : State => -2 * (1 + q 0)) by fun_prop).comp
        Bianchi32.continuous_orbit_joint) 0 t
  have hh : Tendsto (fun n => seedHeight (y n) t) atTop (𝓝 (seedHeight x t)) :=
    ((ht.tendsto x.val).comp hval).rexp
  have hr := ((show Continuous (fun z : State => z 3) from continuous_apply _).tendsto _).comp ho
  have hs := ((show Continuous (fun z : State => z 5) from continuous_apply _).tendsto _).comp ho
  have ha := a_pos (orbit_path x) (orbit_pos x) t
  have hp : Tendsto (fun n => Wedge.point (y n) (e n) t ξ) atTop
      (𝓝 (Wedge.point x ε t ξ)) :=
    ho.prodMk_nhds (((hr.div hs ha.ne').const_mul (Real.sqrt 3/2)).prodMk_nhds
      (he.mul (hh.const_mul (Real.exp (-4*ξ)))))
  have hj := (Wedge.jet_smooth (Wedge.point_admissible x ε t ξ)).continuousAt.tendsto.comp hp
  have hf := (Wedge.scalars_smooth.continuous.tendsto _).comp hj
  have hd : Continuous (fun q : State => (Repeated.vi q).delta) := by
    simp only [VI.delta,Repeated.vi]
    fun_prop
  have hl := (((hd.tendsto _).comp ho).log (seedInterior x t).delta.ne')
  have hc := ((Bianchi32.continuous_Sclock t).tendsto x.val).comp hval
  have hχ : Tendsto (fun n => Wedge.seedChi (y n) t) atTop (𝓝 (Wedge.seedChi x t)) :=
    (tendsto_const_nhds.sub (hc.const_mul 2)).add hl
  have hm := (Wedge.correction_smooth _).continuousAt.tendsto.comp hp
  simp only [K,Wedge.physical,Wedge.chi_eq,Wedge.actualJet_eq,Prod.smul_fst,smul_eq_mul]
  exact (((hg.add hχ).add hm).const_mul 2).rexp.mul hf.fst_nhds

/-- Hold a return fixed and take the data limit, then go down the returns.
Reversing the order sends the measurements to the opposite infinity.
The positions may vary along the returns, with an eventual lower bound. -/
def OppositeLimits (x : Bianchi32.Data) (y : ℕ → Bianchi32.Data)
    (T : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 ε) → ∀ (h : ℝ) (g : ℕ → ℝ),
    Tendsto g atTop (𝓝 h) → ∀ L : ℝ, ∀ ξ : ℕ → ℝ,
    (∀ᶠ j in atTop, L ≤ ξ j) →
    (∀ j, Tendsto (fun n => K (y n) (e n) (g n) (T j) (ξ j)) atTop
      (𝓝 (K x ε h (T j) (ξ j)))) ∧
    Tendsto (fun j => K x ε h (T j) (ξ j)) atTop atBot ∧
    (∀ n, Tendsto (fun j => K (y n) (e n) (g n) (T j) (ξ j)) atTop atTop)

theorem interchange_fails {x : Bianchi32.Data} {y : ℕ → Bianchi32.Data}
    {T : ℕ → ℝ} {q : State} (r : Repeated.Returns x.val T q)
    (hy : Tendsto y atTop (𝓝 x)) (hq : ∀ n, Gate.Quiet (y n).val) :
    OppositeLimits x y T := by
  intro ε e he h g hg L ξ hξ
  exact ⟨fun j => finite_time hy he hg (T j) (ξ j),
    physical_returns x ε h (j := id) r tendsto_id hξ,
    fun n => physical_captured (y n) (e n) (g n) (hq n) r.late hξ⟩


/-- The clock constant for a fixed twist κ on the launch graph. -/
def fixedScale (κ : ℝ) (x : Bianchi32.Data) : ℝ :=
  2 * Real.log (|κ| / (2 * Real.sqrt 3 * orbit x.val 0 2))

theorem fixedScale_limit {x : Bianchi32.Data} {y : ℕ → Bianchi32.Data}
    (hy : Tendsto y atTop (𝓝 x)) {κ : ℝ} (hk : κ ≠ 0) :
    Tendsto (fun n => fixedScale κ (y n)) atTop (𝓝 (fixedScale κ x)) := by
  have hr : Tendsto (fun n => orbit (y n).val 0 2) atTop (𝓝 (orbit x.val 0 2)) :=
    (((show Continuous (fun z : State => z 2) from continuous_apply _).comp
      (continuous_orbit 0)).tendsto x.val).comp ((continuous_subtype_val.tendsto x).comp hy)
  have he : 0 < orbit x.val 0 2 := (seedInterior x 0).r
  have hd : 0 < 2 * Real.sqrt 3 * orbit x.val 0 2 := by positivity
  have hm := (tendsto_const_nhds (x := |κ|)).div (hr.const_mul (2 * Real.sqrt 3)) hd.ne'
  exact (hm.log (div_pos (abs_pos.mpr hk) hd).ne').const_mul 2

/-- Curvature and a real wave on a common sequence of crossing times.
The two nonlinear alternatives are part of D. The wave in B remains a
linearized solution on the homogeneous seed. None of its amplitudes
is identified with the parameter of the exact deformation. -/
theorem common_returns :
    ∀ᵐ z ∂volume, z ∈ luData → ∃ x : Bianchi32.Data, x.val = z ∧
      (∀ ε : ℝ, Exact x ε) ∧
      ∃ (T S : ℕ → ℝ) (q : State), Repeated.Returns x.val T q ∧
        AtCenter x T q ∧ Passages x T q ∧ Readings x T ∧
        Tendsto S atTop atTop ∧ Tendsto (fun j => orbit x.val (S j)) atTop (𝓝 Trap.sharp) ∧
        (∀ ε h L K : ℝ, ∀ᶠ j in atTop, ∀ ξ ≥ L,
          (Wedge.physical x ε h (T j) ξ).1 < -K ∧ K < (Wedge.physical x ε h (S j) ξ).1 ∧
          (ε ≠ 0 → Wedge.physicalWedge x ε h (T j) ξ ≠ 0)) ∧
      ∃ y : ℕ → Bianchi32.Data, OppositeLimits x y T ∧ Tendsto y atTop (𝓝 x) ∧
        (∀ n, y n ≠ x ∧ Gate.Quiet (y n).val ∧ PhysicalTail (y n)) ∧
        ∀ ε : ℝ, ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 ε) →
          SmoothApproach y e x ε ∧ ∀ n, Exact (y n) (e n) := by
  filter_upwards [physical_alternative] with z h hz
  obtain ⟨x,hx,he,⟨T,S,q,r,hs,ho,hw⟩,y,hy,hq,ha⟩ := h hz
  exact ⟨x,hx,he,T,S,q,r,center_of_returns r,passages_of_returns r,readings_of_returns r,hs,ho,hw,
    y,interchange_fails r hy (fun n => (hq n).2.1),hy,hq,ha⟩

end Common

module
public import Repeated.Growth
public import Repeated.Physical
public import Repeated.Horizon

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Elementwise

/-! # Repeated propagation on exceptional vacuum backgrounds -/

variable {x : Data} {k s : ℝ} {T : ℕ → ℝ} {q : State} {v : Wave} {m : ℝ → Mode ℂ}

theorem Grows.congr {y z : ℕ → ℝ} (h : Grows T y) (he : y =ᶠ[atTop] z) : Grows T z := by
  obtain ⟨hl,c,hc,h⟩ := h
  refine ⟨hl.congr' he,c,hc,fun p hp => ?_⟩
  filter_upwards [h p hp,he] with j hj he'
  rw [← he']
  exact hj

/-- B1: composition through an intermediate measured cut.
No observation assumptions are imposed at intervening times. -/
theorem two_passages (hx : x ∈ positiveData) (hk : k ≠ 0) {u : ℝ}
    (hu : Good (orbit x u)) (hw : (bg (orbit x u)).U 3 ≠ 0) (s t : ℝ) :
    transfer x k u t * transfer x k s u = transfer x k s t ∧
    relTransfer x k u t * relTransfer x k s u = relTransfer x k s t :=
  ⟨transfer_mul hx hk hu s t, relTransfer_mul hx hk hw s t⟩

/-- B2: intervening returns can be arbitrarily numerous. -/
theorem finite_passages (hx : x ∈ positiveData) (hk : k ≠ 0)
    (t : ℕ → ℝ) (n : ℕ) :
    ((List.range n).reverse.map (fun i => travel x k (t i) (t (i+1)))).prod =
      travel x k (t 0) (t n) ∧
    (travel x k (t 0) (t n)).det = weightAt x k (t n) / weightAt x k (t 0) :=
  ⟨fund_prod _ (evolution_continuous hx hk) t n, travel_volume hx hk _ _⟩

/-- Both instruments are evaluated on a single solution. The two real
quadratures of the level readout can be decoded at arbitrary spatial points. -/
def Signals (x : Data) (k : ℝ) (T : ℕ → ℝ) (m : ℝ → Mode ℂ) : Prop :=
  (∀ (y : ℕ → ℂ) (u : ℕ → ℝ),
    Grows T (fun j => ‖decoded x k m (T j) (y j) (u j)‖)) ∧
  Grows T (fun j => ‖pairReadout (state x (T j)) (freq k) (m (T j))‖)

theorem Returns.signals (r : Returns x T q) (hk : k ≠ 0) (s : ℝ) :
    ∀ᵐ v : Wave ∂volume, ∃ m : ℝ → Mode ℂ, Physical x k s v m ∧ Signals x k T m := by
  filter_upwards [(r.measured hk s).typical r, (r.relational hk s).typical r] with v hv hr
  obtain ⟨m,hm⟩ := realization r.positive hk s v
  refine ⟨m,hm,fun y u => hv.congr ?_,hr.congr ?_⟩
  · filter_upwards [r.regular] with j hj
    rw [hm.decoded_eq r.positive hk hj.1.1, norm_smul, unphase_norm, one_mul]
  · filter_upwards [r.regular] with j hj
    rw [hm.pair r.positive hk hj.2, norm_smul, unphase_norm, one_mul]

/-- B3. The background chooses the crossings before either the nonzero
group frequency or the initial time is chosen. Only then is a null set
of incident data discarded. The solution lives on the entire real line. -/
theorem single_wave :
    ∀ᵐ x ∂volume, x ∈ luData →
      IntegrableOn (fun t => orbit x t 5) (Ici (0:ℝ)) volume ∧
      ∃ T q, Returns x T q ∧
        (∀ᶠ j in atTop, Good (orbit x (T j)) ∧ (bg (orbit x (T j))).U 3 ≠ 0) ∧
        ∀ k : ℝ, k ≠ 0 → ∀ s : ℝ, ∀ᵐ v : Wave ∂volume,
          ∃ m : ℝ → Mode ℂ, Physical x k s v m ∧ Signals x k T m := by
  filter_upwards [returns, horizon] with x hx h hx'
  obtain ⟨T,q,r⟩ := hx hx'
  exact ⟨h r.positive, T,q,r,r.regular,fun _ hk s => r.signals hk s⟩

/-- A common physical channel and a common subsequence work off
one complex hyperplane. This bound has no loss in the crossing index. -/
theorem Returns.one_channel (r : Returns x T q) (hk : k ≠ 0) (s : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (i : Fin 4) (L : Wave →ₗ[ℂ] ℂ), L ≠ 0 ∧
      ∀ v, L v ≠ 0 → ∃ m : ℝ → Mode ℂ, Physical x k s v m ∧
        let y := fun n => ‖pairReadout (state x (T (φ n))) (freq k) (m (T (φ n))) i‖
        Tendsto y atTop atTop ∧ ∃ c : ℝ, 0 < c ∧
          ∀ᶠ n in atTop, c * (T (φ n))^2 ≤ (y n)^4 := by
  obtain ⟨φ,hφ,i,L,hL,hw⟩ := (r.relational hk s).channel r
  refine ⟨φ,hφ,i,L,hL,fun v hv => ?_⟩
  obtain ⟨m,hm⟩ := realization r.positive hk s v
  obtain ⟨ht,c,hc,hb⟩ := hw v hv
  refine ⟨m,hm,ht.congr' ?_,c,hc,?_⟩
  · filter_upwards [hφ.tendsto_atTop.eventually r.regular] with n hn
    rw [hm.pair r.positive hk hn.2, Pi.smul_apply, norm_smul, unphase_norm, one_mul]
  · filter_upwards [hφ.tendsto_atTop.eventually r.regular,hb] with n hn hn'
    rw [hm.pair r.positive hk hn.2, Pi.smul_apply, norm_smul, unphase_norm, one_mul]
    exact hn'

end Repeated

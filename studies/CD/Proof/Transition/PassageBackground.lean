module
public import Transition.PassageBase
public import Transition.Instance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Passage
open Filter Set Tilt Interior InteriorSeed
open scoped Topology

/-! # Background windows at arbitrary positive curvature parameters

The center uses the areal speed dRef m / q.d. One tolerance on the
Hubble variables suffices both to construct a background and to restrict
an existing normalized evolution. Only the radius is initialized anew
in the latter case.
-/

/-- A visit on the chosen curvature branch, in its own centered chart. -/
structure Visit (m : ℝ) (q : VI) (A : ℝ → Base ℝ) : Prop where
  centered : Centered m q
  rpos : 0 < q.r
  apos : 0 < q.a
  value : A 0 = q.base (dRef m / q.d)

variable {m L δ ε : ℝ} {q : VI} {A : ℝ → Base ℝ}

theorem Visit.speed_pos (h : Visit m q A) : 0 < dRef m / q.d :=
  div_pos (dRef_pos _) (q.timelike h.centered.gauss h.centered.momentum h.rpos.ne').1

theorem Visit.twist_ne (h : Visit m q A) : q.twist 1 1 1 ≠ 0 :=
  q.twist_ne one_ne_zero one_ne_zero one_ne_zero h.rpos.ne'

theorem Visit.tilt_value (h : Visit m q A) : (A 0).h = q.a / dRef m := by
  have hd := (q.timelike h.centered.gauss h.centered.momentum h.rpos.ne').1
  rw [h.value, VI.base]
  dsimp only
  rw [mul_div_cancel₀ _ hd.ne']

/-- For a prescribed trajectory the tilt stays fixed on the whole
observation window, even though its evolution is expressed using e. -/
theorem Visit.fixed (h : Visit m q A) (hL : 0 ≤ L)
    (he : Clock.Evolution L A) (hr : RegularWindow L A) :
    ∀ t ∈ Clock.window L, (A t).h = q.a / dRef m := by
  have hc : 0 < (A 0).c := by rw [h.value]; exact h.speed_pos
  intro t ht
  exact (he.speed_tilt hL (fun s hs => (hr s hs).1) hc t ht).2.trans h.tilt_value

theorem Visit.regular {R : ℝ → ℝ} (h : Visit m q A) (hL : 0 ≤ L)
    (he : Clock.Evolution L A) (hc : Clock.Close m m L ε A R) :
    RegularWindow L A := by
  have hs (u) (hu : u ∈ Clock.window L) : |(A u).e| < 1 :=
    (hc.tilt u hu).trans_lt (by linarith only [hc.toData.small_error])
  obtain ⟨hC,_,_,_,_,hZ⟩ :=
    q.on_shell h.speed_pos.ne' h.centered.gauss h.centered.momentum h.rpos.ne'
  have hn : 0 < (A 0).N := by
    rw [h.value]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos h.rpos))
      (q.timelike h.centered.gauss h.centered.momentum h.rpos.ne').2
  have H := he.onShell hL hs hn (by rw [h.value]; exact h.speed_pos)
    (by rw [h.value]; exact hC) (by rw [h.value]; exact hZ)
  exact fun s hu => ⟨hs s hu, H s hu⟩

/-- The nonunit central speed requires a separate denominator estimate. -/
theorem speed_bound (hq : Centered m q) (hε : 0 < ε)
    (hb : budget m q ≤ min (dRef m/2) (ε * (dRef m/2))) :
    |dRef m / q.d - 1| ≤ ε := by
  have ha : |q.d - dRef m| ≤ budget m q := by
    unfold budget
    linarith [hq.anonneg, sq_nonneg q.r]
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (ha.trans hb)
  have hd : dRef m/2 ≤ q.d := by linarith [(abs_le.mp h₁).1]
  have hp : 0 < q.d := lt_of_lt_of_le (half_pos (dRef_pos m)) hd
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, abs_sub_comm, div_le_iff₀ hp]
  exact h₂.trans (mul_le_mul_of_nonneg_left hd hε.le)

private structure Initial (m ε : ℝ) (a : Base ℝ) : Prop where
  shear : ‖a.U - Background.taub m 0‖ ≤ ε
  tilt : |a.e| ≤ ε
  twist : |a.N| ≤ ε
  speed : |a.c - 1| ≤ ε

private theorem initial_budget (hm : 0 < m) (hε : 0 < ε) :
    ∃ σ > 0, ∀ q : VI, Centered m q → budget m q ≤ σ →
      Initial m ε (q.base (dRef m / q.d)) := by
  obtain ⟨τ,hτ,ht⟩ := close_of_small_budget hm hε
  have hd := dRef_pos m
  refine ⟨min τ (min (dRef m/2) (ε * (dRef m/2))), by positivity, ?_⟩
  intro q hq hb
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb
  have h := ht q hq h₁
  have hspeed := speed_bound hq hε h₂
  have hdist : |q.d - dRef m| ≤ dRef m/2 := by
    refine le_trans ?_ (le_min_iff.mp h₂).1
    unfold budget
    linarith [hq.anonneg,sq_nonneg q.r]
  have hp : 0 < q.d := by linarith [(abs_le.mp hdist).1]
  refine ⟨h.shear,?_,h.twist,hspeed⟩
  rw [q.base_e (div_pos hd hp).ne',← q.base_e (c := 1) one_ne_zero]
  exact h.tilt

private structure Allowance (m L δ ε : ℝ) : Prop where
  pos : 0 < ε
  target : ε * Real.exp (Background.K m * (L+2)) ≤ δ
  tilt : ε * Real.exp (Background.K m * (L+2)) < 1/2
  clock : (8+4*m^2) * ε * Real.exp (((Background.K m : ℝ)+1)*(L+2)) ≤ 1/2

private theorem allowance (m L : ℝ) (hδ : 0 < δ) :
    ∃ ε, Allowance m L δ ε := by
  let D := Real.exp (Background.K m * (L+2))
  let C := (8+4*m^2) * Real.exp (((Background.K m : ℝ)+1)*(L+2))
  have hd : 0 < D := Real.exp_pos _
  have hc : 0 < C := by unfold C; positivity
  let ε := min (min δ (1/4) / D) ((1/2)/C)
  have h₁ : ε * D ≤ min δ (1/4) := (le_div_iff₀ hd).mp (min_le_left _ _)
  have h₂ : ε * C ≤ 1/2 := (le_div_iff₀ hc).mp (min_le_right _ _)
  refine ⟨ε, by unfold ε; positivity, (le_min_iff.mp h₁).1,
    (le_min_iff.mp h₁).2.trans_lt (by norm_num), ?_⟩
  rw [mul_comm (8+4*m^2) ε,mul_assoc]
  exact h₂

/-- A single budget works for every admissible seed. The background,
the matched radius and the constraints are conclusions. -/
theorem exists_background (hm : 0 < m) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ σ > 0, ∀ q : VI, Centered m q → 0 < q.r → 0 < q.a → budget m q ≤ σ →
      ∃ (A : ℝ → Base ℝ) (R : ℝ → ℝ),
        A 0 = q.base (dRef m / q.d) ∧ (∀ t, (A t).h = (q.base (dRef m / q.d)).h) ∧
        Clock.Evolution L A ∧ RegularWindow L A ∧
        ∃ η ≥ 0, η ≤ δ ∧ Clock.Close m m L η A R ∧ Clock.error m L η ≤ 1/2 := by
  obtain ⟨ε,hε⟩ := allowance m L hδ
  obtain ⟨σ,hσ,hinit⟩ := initial_budget hm hε.pos
  refine ⟨σ,hσ,?_⟩
  intro q hq hr ha hb
  have hi := hinit q hq hb
  obtain ⟨A,R,h0,hf,he,_,_,_,hc,herr⟩ :=
    Clock.exists_of_center_sharp (q.base (dRef m / q.d)) (abs_of_pos hm).le hL
      hi.shear hi.tilt hi.twist hi.speed hε.clock
  have hv : Visit m q A := ⟨hq,hr,ha,h0⟩
  exact ⟨A,R,h0,hf,he,hv.regular hL he hc,_,hc.nonneg,hε.target,hc,herr⟩


/-- The same central budget applies when the orbit is prescribed. Only
the areal radius must be constructed. -/
theorem background_for_evolution (hm : 0 < m) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ σ > 0, ∀ {q : VI} {A : ℝ → Base ℝ},
      Visit m q A → budget m q ≤ σ → Clock.Evolution L A →
      RegularWindow L A ∧ ∃ (R : ℝ → ℝ) (η : ℝ), 0 ≤ η ∧ η ≤ δ ∧
        Clock.Close m m L η A R ∧ Clock.error m L η ≤ 1/2 := by
  obtain ⟨ε,hε⟩ := allowance m L hδ
  obtain ⟨σ,hσ,hinit⟩ := initial_budget hm hε.pos
  refine ⟨σ,hσ,?_⟩
  intro q A hv hb he
  have hi : Initial m ε (A 0) := by
    rw [hv.value]
    exact hinit q hv.centered hb
  have small (s : ℝ) (hs : s ∈ Clock.window L) : |(A s).e| < 1/2 := by
    have H := Clock.center_bound (abs_of_pos hm).le he
      hi.shear hi.tilt hi.twist hi.speed hε.tilt s hs
    rw [Background.model,Background.dist_reference,max_le_iff,max_le_iff,max_le_iff] at H
    refine H.2.1.trans_lt (lt_of_le_of_lt ?_ hε.tilt)
    have hu := abs_le.mpr (show -(L+2) ≤ s ∧ s ≤ L+2 from hs)
    have hp := hε.pos
    gcongr
  obtain ⟨R,hR,h0,dR⟩ := Clock.radius_primitive hL he
    (fun s hs => Background.tilt_margin (small s hs).le)
  obtain ⟨hc,herr⟩ := Clock.of_center_sharp (abs_of_pos hm).le hL he hR.continuousOn h0
    (fun s hs _ => dR s (Ioo_subset_Icc_self hs)) hi.shear hi.tilt hi.twist hi.speed hε.clock
  exact ⟨hv.regular hL he hc,R,_,hc.nonneg,hε.target,hc,herr⟩

private theorem select_visits {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ j in atTop, P n j) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, P n (k n) := by
  choose t ht using fun n => eventually_atTop.1 (h n)
  let k := Nat.rec (motive := fun _ => ℕ) (t 0) (fun n j => max (t (n+1)) (j+1))
  refine ⟨k, strictMono_nat_of_lt_succ (fun n => ?_), fun n => ht n (k n) ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self (k n)) (le_max_right _ _)
  · cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _

/-- Select increasingly late visits of the supplied evolutions. At each
index both the desired length and the desired accuracy can be prescribed
independently. No recurrence rate or convergence of the radii is assumed. -/
theorem background_along_returns {Q : ℕ → VI} {A : ℕ → ℝ → Base ℝ} {D δ : ℕ → ℝ}
    (hm : 0 < m) (hD : ∀ n, 0 ≤ D n) (hδ : ∀ n, 0 < δ n)
    (h : ∀ᶠ j in atTop, Visit m (Q j) (A j))
    (hb : Tendsto (fun j => budget m (Q j)) atTop (𝓝 0))
    (he : ∀ n, ∀ᶠ j in atTop, Clock.Evolution (D n) (A j)) :
    ∃ (k : ℕ → ℕ) (R : ℕ → ℝ → ℝ) (η : ℕ → ℝ), StrictMono k ∧
      ∀ n, Visit m (Q (k n)) (A (k n)) ∧ Clock.Evolution (D n) (A (k n)) ∧
        RegularWindow (D n) (A (k n)) ∧ 0 ≤ η n ∧ η n ≤ δ n ∧
        Clock.Close m m (D n) (η n) (A (k n)) (R n) ∧ Clock.error m (D n) (η n) ≤ 1/2 := by
  have good (n : ℕ) : ∀ᶠ j in atTop, Visit m (Q j) (A j) ∧
      Clock.Evolution (D n) (A j) ∧ RegularWindow (D n) (A j) ∧
      ∃ (R : ℝ → ℝ) (η : ℝ), 0 ≤ η ∧ η ≤ δ n ∧
        Clock.Close m m (D n) η (A j) R ∧ Clock.error m (D n) η ≤ 1/2 := by
    obtain ⟨σ,hσ,hw⟩ := background_for_evolution hm (hD n) (hδ n)
    filter_upwards [h,he n,hb.eventually_lt_const hσ] with j hj hE hz
    exact ⟨hj,hE,hw hj hz.le hE⟩
  obtain ⟨k,hk,hk'⟩ := select_visits good
  choose R η hR using fun n => (hk' n).2.2.2
  exact ⟨k,R,η,hk,fun n => ⟨(hk' n).1,(hk' n).2.1,(hk' n).2.2.1,hR n⟩⟩

end Transition.Passage


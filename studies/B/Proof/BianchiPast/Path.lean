module
public import BianchiZero.State
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Complete constrained trajectories and compactness -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


structure Path (f : ℝ → State) : Prop where
  ode : IsOrbit f
  stays : ∀ t, f t ∈ space

def Sector (q : State) : Prop := q ∈ space ∧ 0 < q 5 ∧ 0 < q 2

def Acc (f : ℝ → State) (q : State) : Prop := MapClusterPt q atTop f

theorem path_through {q : State} (h : q ∈ space) :
    ∃ f, Path f ∧ f 0 = q := by
  obtain ⟨f,⟨he,hf⟩,_⟩ := orbit_exists_unique h
  exact ⟨f,⟨hf,hf.stays (he.symm ▸ h)⟩,he⟩

lemma coord (q : State) (hq : q ∈ space) (i : Fin 6) : |q i| ≤ 2 := by
  have H := hq.1
  unfold gauss at H
  have hxz := sq_nonneg (q 0 + 2*q 1)
  have hzx := sq_nonneg (q 1 + 2*q 0)
  have hr := sq_nonneg (q 2)
  have hb := sq_nonneg (q 3)
  have hn := sq_nonneg (q 4)
  have ha := sq_nonneg (q 5)
  have h : q i ^ 2 ≤ 2^2 := by fin_cases i <;> norm_num <;> nlinarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' h (by norm_num))

lemma coord_ball (q : State) (hq : q ∈ space) : q ∈ closedBall (0 : State) 2 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  exact fun i => coord q hq i

variable {f g : ℝ → State} {q : State}

lemma Path.cont (h : Path f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (h.ode t).continuousAt

lemma Path.at_i (h : Path f) (t : ℝ) (i : Fin 6) :
    HasDerivAt (fun s => f s i) (field (f t) i) t :=
  hasDerivAt_pi.mp (h.ode t) i

lemma Path.shift (h : Path f) (a : ℝ) : Path (fun t => f (a + t)) := by
  refine ⟨fun t => ?_,fun t => h.stays _⟩
  simpa [Function.comp_def] using! (h.ode (a+t)).scomp t ((hasDerivAt_id' t).const_add a)

lemma Path.never_zero (h : Path f) (i : Fin 6) (c : State → ℝ)
    (hc : Continuous c) (he : ∀ p, field p i = c p * p i)
    (h0 : f 0 i ≠ 0) (t : ℝ) : f t i ≠ 0 := by
  intro ht
  apply h0
  exact scalar_zero isOpen_univ isPreconnected_univ (f := fun s => f s i)
    (b := fun s => c (f s)) (fun s _ => (hc.comp h.cont).continuousAt)
    (fun s _ => by rw [← he]; exact h.at_i s i) (mem_univ t) ht 0 trivial

lemma Path.positive (h : Path f) (i : Fin 6) (c : State → ℝ)
    (hc : Continuous c) (he : ∀ p, field p i = c p * p i)
    (h0 : 0 < f 0 i) (t : ℝ) : 0 < f t i := by
  by_contra! hle
  have hc' : Continuous (fun s => f s i) := (continuous_apply i).comp h.cont
  obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value
    (mem_univ t) (mem_univ 0) hc'.continuousOn (show (0:ℝ) ∈ Icc (f t i) (f 0 i) from ⟨hle,h0.le⟩)
  exact h.never_zero i c hc he h0.ne' s hs

lemma Path.sector (h : Path f) (hs : Sector (f 0)) (t : ℝ) : Sector (f t) := by
  refine ⟨h.stays t,?_,?_⟩
  · exact h.positive 5 (fun q => -2+2*radial q+q 1) (by unfold radial; fun_prop)
      (by intro; simp [field]) hs.2.1 t
  · exact h.positive 2 (fun q => 2*radial q-q 0-2*q 1) (by unfold radial; fun_prop)
      (by intro; simp [field]) hs.2.2 t

lemma Path.limit_in (h : Path f) (hp : Acc f q) : q ∈ space :=
  space_compact.isClosed.mem_of_mapClusterPt hp (.of_forall h.stays)

lemma Path.has_acc (h : Path f) : ∃ q, Acc f q := by
  obtain ⟨q,_,hq⟩ := space_compact.exists_mapClusterPt_of_frequently
    (f := f) (l := atTop) (Eventually.of_forall h.stays).frequently
  exact ⟨q,hq⟩

lemma Path.tail (h : Path f) {P : State → Prop}
    (hp : ∀ q, Acc f q → ∀ᶠ p in 𝓝 q, P p) :
    ∀ᶠ t in atTop, P (f t) := by
  suffices hh : ∃ U : Set State, IsOpen U ∧ (∀ q, Acc f q → q ∈ U) ∧ ∀ x ∈ U, P x by
    obtain ⟨U,ho,hu,hs⟩ := hh
    by_contra hbad
    have a : ∃ᶠ t in atTop, f t ∈ space ∩ Uᶜ := by
      exact ((show ∃ᶠ t in atTop, ¬ P (f t) from by simpa [frequently_atTop] using hbad)).mono
        fun t ht => ⟨h.stays t,fun hx => ht (hs _ hx)⟩
    obtain ⟨q,hq,hc⟩ := (space_compact.inter_right ho.isClosed_compl).exists_mapClusterPt_of_frequently a
    exact hq.2 (hu _ hc)
  exact ⟨interior {x | P x},isOpen_interior,fun q hq => mem_interior_iff_mem_nhds.mpr
    (hp q hq),fun _ hx => interior_subset hx⟩

lemma Path.lim_val (h : Path f) {Y : Type} [TopologicalSpace Y] {v : State → Y} {y : Y}
    (hv : Continuous v) (hp : ∀ q, Acc f q → v q = y) :
    Tendsto (fun t => v (f t)) atTop (𝓝 y) := by
  apply tendsto_def.mpr
  intro s hs
  exact h.tail (P := fun q => v q ∈ s) fun q hq =>
    hv.continuousAt (by rw [hp q hq]; exact hs)

lemma Acc.val {Y : Type} [TopologicalSpace Y] [T2Space Y] (hp : Acc f q)
    {v : State → Y} {y : Y} (hv : Continuous v)
    (ht : Tendsto (fun t => v (f t)) atTop (𝓝 y)) : v q = y := by
  by_contra h
  obtain ⟨U,V,hU,hV,hu,hv',hd⟩ := t2_separation h
  obtain ⟨t,hu',hv''⟩ := ((show MapClusterPt q atTop f from hp).frequently (hv.continuousAt.eventually (hU.eventually_mem hu))
    |>.and_eventually (ht.eventually (hV.eventually_mem hv'))).exists
  exact disjoint_left.mp hd hu' hv''

lemma growth (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : ℝ → State, Path f → Path g →
      dist (f t) (g t) ≤ C * dist (f 0) (g 0) := by
  obtain ⟨K,hK⟩ := field_smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : State) 2) (isCompact_closedBall _ _)
  refine ⟨Real.exp (K * |t|), Real.exp_pos _, ?_⟩
  intro f g hf hg
  rcases le_total 0 t with ht|ht
  · have H := dist_le_of_trajectories_ODE_of_mem (v := fun _ => field)
      (s := fun _ => closedBall (0 : State) 2) (a := 0) (b := t) (fun _ _ => hK)
      hf.cont.continuousOn (fun s _ => (hf.ode s).hasDerivWithinAt)
      (fun s _ => coord_ball _ (hf.stays s))
      hg.cont.continuousOn (fun s _ => (hg.ode s).hasDerivWithinAt)
      (fun s _ => coord_ball _ (hg.stays s)) le_rfl t ⟨ht,le_rfl⟩
    simpa [abs_of_nonneg ht,mul_comm] using H
  · have hrev {f : ℝ → State} (hf : Path f) (u : ℝ) :
        HasDerivAt (fun s => f (-s)) (-field (f (-u))) u := by
      simpa [Function.comp_def] using! (hf.ode (-u)).scomp u (hasDerivAt_id' u).neg
    have H := dist_le_of_trajectories_ODE_of_mem (v := fun _ q => -field q)
      (s := fun _ => closedBall (0 : State) 2) (a := 0) (b := -t) (fun _ _ => hK.neg)
      (hf.cont.comp continuous_neg).continuousOn (fun s _ => (hrev hf s).hasDerivWithinAt)
      (fun s _ => coord_ball _ (hf.stays (-s)))
      (hg.cont.comp continuous_neg).continuousOn (fun s _ => (hrev hg s).hasDerivWithinAt)
      (fun s _ => coord_ball _ (hg.stays (-s))) le_rfl (-t) ⟨neg_nonneg.mpr ht,le_rfl⟩
    simpa [abs_of_nonpos ht,mul_comm,Function.comp_def] using H

lemma Acc.along (h : Path f) (hg : Path g) (hq : Acc f (g 0)) (s : ℝ) :
    Acc f (g s) := by
  obtain ⟨C,hC,hgrow⟩ := growth s
  apply mapClusterPt_iff_frequently.mpr
  intro U hU
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  apply frequently_atTop.mpr
  intro t
  obtain ⟨u,hu,hd⟩ := frequently_atTop.mp
    ((show MapClusterPt (g 0) atTop f from hq).frequently (ball_mem_nhds _ (div_pos hε hC))) (t-s)
  refine ⟨u+s,by linarith,hsub ?_⟩
  have H := hgrow (fun y => f (u+y)) g (Path.shift ‹Path f› u) hg
  simp only [add_zero] at H
  exact H.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hd)

end BianchiPast

module
public import Nonlinear.Launch
public import Nonlinear.TrapBase

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter
open scoped Topology

/-! A connected family of exact late states, one on each side of the
resonant ray. There is no uniform-in-angle assumption on the initial
data. The same compact interval is used after a scale has been chosen. -/

variable {O : Set Data} {l r : ℝ}

structure Beam (O : Set Data) (l r : ℝ) where
  T : ℕ → ℝ
  f : ℕ → Icc l r → Data
  grow : Tendsto T atTop atTop
  cf : ∀ n, Continuous (f n)
  late : ∀ n p, LateState O 0 (f n p)
  enter : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (x : ℕ → Icc l r) (y : Icc l r),
    Tendsto x atTop (𝓝 y) → ∃ Y : W, Inside Y ∧ Y.v < Y.u ∧ Y.v < Y.m ∧
      AtRay (fun n => f (k n) (x n)) (T ∘ k) Y (unitDir (hp y.val 0))

private theorem scale_inner {Y : W} {C : ℝ} (hi : Inner Y) (hc : 0 < C) :
    Inner (mulW C Y) := by
  refine ⟨?_,mul_lt_mul_of_pos_left hi.2.1 hc,mul_lt_mul_of_pos_left hi.2.2 hc⟩
  intro i
  rw [coord_mul]
  exact mul_pos hc (hi.1 i)

set_option maxHeartbeats 600000 in
private theorem attain {u : Center} {w q C : ℝ} {a : ℝ → ℝ} (hC : 0 < C)
    (beam : Pencil O u w)
    (ha : ∀ p ∈ Icc l r, ContinuousAt a p ∧ Window u w (a p) ∧
      Inner (base.leg q p (13/20)) ∧
      GoodPath (Transport.line (a p) (u 1) (u 2) (u 3)) (wave (a p))
        (mulW C (base.leg q p (13/20))) (unitDir (hp p 0))) :
    Nonempty (Beam O l r) := by
  let P (p : Icc l r) := a p
  let M (p : Icc l r) := mulW C (base.leg q p (13/20))
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun x =>
    (ha x x.property).1.comp continuous_subtype_val.continuousAt
  have hw (p : Icc l r) := (ha p p.property).2.1
  obtain ⟨F⟩ := family_of_pencil beam cp (fun x =>
    ⟨⟨(hw x).1.1.le,(hw x).1.2.le⟩,(hw x).2⟩) 0
  have hc : Continuous (fun p => height (M p) - u 3) := by
    simp only [M,leg,pt,base,num,den,spin,joint,height,mulW]
    fun_prop
  let t (n : ℕ) (p : Icc l r) := (height (M p) - u 3)*max (F.T n) 0
  let f (n : ℕ) (p : Icc l r) := advance (F.d n p) (t n p)
  refine ⟨F.T,f,F.grow,?_,?_,?_⟩
  · intro n
    have hc' : Continuous (t n) := hc.mul continuous_const
    simpa only [Function.comp_def,f] using advance_cont.comp ((F.cd n).prodMk hc')
  · intro n x
    have hh := Flight.gain (ha x x.property).2.2.2
    rw [line_height] at hh
    exact advance_late (F.late n x) (mul_nonneg (sub_nonneg.mpr hh.le) (le_max_right _ _))
  · intro k hk x y hx
    have hi := scale_inner (ha y y.property).2.2.1 hC
    refine ⟨M y,hi.1,hi.2.1,hi.2.2,?_⟩
    have hv := F.converge k hk x y hx
    obtain ⟨L,sc⟩ := scale_available (F.grow.comp hk)
    have ht : Tendsto (fun n => t (k n) (x n) / (F.T ∘ k) n) atTop
        (𝓝 (height (M y) - height (Transport.line (P y) (u 1) (u 2) (u 3)))) := by
      rw [line_height]
      refine ((hc.tendsto y).comp hx).congr' ?_
      filter_upwards [sc.top.eventually (eventually_gt_atTop 0)] with n hn
      change (height (M (x n)) - u 3) = ((height (M (x n)) - u 3) * max ((F.T ∘ k) n) 0) / ((F.T ∘ k) n)
      rw [max_eq_left hn.le,mul_div_cancel_right₀ _ hn.ne']
    exact Flight.propagate Flight.enter Flight.finish Flight.pass sc (ha y y.property).2.2.2
      hi.1 hv (clear_of_inside sc hv (hw y).2) ht

/-- The receiving interval may be chosen inside any prescribed
neighborhood. All data on it are obtained from the given open set. -/
theorem obtain_beam (hO : IsOpen O) (ho : O.Nonempty)
    {A : Set ℝ} (ha : A ∈ 𝓝 target) :
    ∃ l r, l < target ∧ target < r ∧ Icc l r ⊆ A ∧ Nonempty (Beam O l r) := by
  obtain ⟨u,w,hu,hw,hbeam⟩ := pencil_of_windows (sampling O hO ho exceptional exceptional_countable)
  obtain ⟨C,q,a,hC,hh⟩ := launch_gate hu hw
  obtain ⟨l₀,r₀,⟨hl,hr⟩,hp⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hh.and (eventually_mem_set.mpr ha))
  obtain ⟨l,hll,hl'⟩ := exists_between hl
  obtain ⟨r,hr',hrr⟩ := exists_between hr
  have hs : Icc l r ⊆ Ioo l₀ r₀ :=
    fun _ hx => ⟨hll.trans_le hx.1,hx.2.trans_lt hrr⟩
  exact ⟨l,r,hl',hr',fun _ hx => (hp (hs hx)).2,attain hC hbeam (fun _ hx => (hp (hs hx)).1)⟩

end Nonlinear.Gate

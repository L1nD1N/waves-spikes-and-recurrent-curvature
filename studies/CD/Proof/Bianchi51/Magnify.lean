module
public import Bianchi51.Frames

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

/-! The squared denominator sets the scale for the inverse projective action. -/
variable {g : Basis2} {x p q t D : ℝ} {S : Set ℝ}

theorem inv_den_eq (g : Basis2) (h : Standard g) (x : ℝ) :
    g.adj.den x = (g.c:ℝ) * (pivot g - x) := by
  have hc := h.pos
  simp only [den,adj,pivot,Int.cast_neg]
  field_simp
  ring

theorem inv_frac_eq (h : Standard g) (hx : x ≠ pivot g) :
    g.adj.frac x = mesh g / (pivot g - x) - tailRatio g := by
  have hc := h.pos
  have hd : (g.a:ℝ)*g.d - g.b*g.c = 1 := by exact_mod_cast h.det
  have he := sub_ne_zero.mpr hx.symm
  rw [frac,inv_den_eq _ h]
  have hi : g.adj.num x + tailRatio g * (g.c:ℝ) * (pivot g - x) = 1/(g.c:ℝ) := by
    simp only [num,adj,Int.cast_neg,tailRatio,pivot]
    field_simp
    linear_combination hd
  rw [eq_sub_iff_add_eq]
  unfold mesh
  field_simp
  linear_combination (eq_div_iff hc.ne').mp hi

theorem inv_ratio (h : Standard g) (x q : ℝ) :
    g.adj.den x / g.adj.den q = (pivot g - x)/(pivot g - q) := by
  rw [inv_den_eq _ h,inv_den_eq _ h,mul_div_mul_left _ _ h.pos.ne']

def backWindow (g : Basis2) (t : ℝ) := pivot g - mesh g / (t + tailRatio g)

theorem window_close (h : Standard g) (hp : |p - pivot g| < mesh g) (ht : 2 < t) :
    |p - backWindow g t| ≤ 2*mesh g := by
  have hh : 1 < t + tailRatio g := by linarith [h.tail.1]
  have hd : 0 < t + tailRatio g := by linarith
  have hu : mesh g / (t + tailRatio g) ≤ mesh g :=
    div_le_self h.small.le hh.le
  unfold backWindow
  rw [abs_le]
  constructor <;> linarith [abs_lt.mp hp, div_pos h.small hd]

theorem scaled_gap (h : Standard g) (ht : 2 < t) (x : ℝ) :
    (pivot g - x) / mesh g = 1 / (t + tailRatio g) - (x - backWindow g t) / mesh g := by
  have hm := h.small
  have hd : 0 < t + tailRatio g := by linarith [h.tail.1]
  unfold backWindow
  field_simp
  ring

/-- A positive-measure family of forward endpoints supplies, with the
backward endpoint fixed, a sequence in the family whose transformed forward
endpoint has any prescribed limit t > 2. The backward limit is independent of t. -/
theorem magnify (q : ℝ) (hs : MeasureTheory.volume S ≠ 0) :
    ∃ D ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 2 < t →
    ∃ (g : ℕ → Basis2) (z : ℕ → ℝ), (∀ n, (g n).Valid) ∧ (∀ n, z n ∈ S) ∧
      Tendsto (fun n => (g n).frac q) atTop (𝓝 (-D)) ∧
      Tendsto (fun n => (g n).frac (z n)) atTop (𝓝 t) ∧
      Tendsto (fun n => (g n).den (z n) / (g n).den q) atTop (𝓝 0) := by
  obtain ⟨p,hp,hneq,hS⟩ := density_away q hs
  obtain ⟨f,D,hD,hf,hpiv,hmesh,hd⟩ := dirichlet_frames hp
  have hm := (tendsto_nhdsWithin_iff.mp hmesh).1
  have hlim : Tendsto (fun n => pivot (f n)) atTop (𝓝 p) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hm.eventually (gt_mem_nhds he)] with n hn
    rw [Real.dist_eq,abs_sub_comm]
    exact (hpiv n).trans hn
  have hback : Tendsto (fun n => pivot (f n) - q) atTop (𝓝 (p-q)) := hlim.sub_const q
  have hq : Tendsto (fun n => (f n).adj.frac q) atTop (𝓝 (-D)) := by
    have H := (hm.div hback (sub_ne_zero.mpr hneq)).sub hd
    rw [zero_div,zero_sub] at H
    refine H.congr' ?_
    filter_upwards [hlim.eventually_ne hneq] with n hn
    exact (inv_frac_eq (hf n) (Ne.symm hn)).symm
  refine ⟨D,hD,?_⟩
  intro t ht
  obtain ⟨z,hz,hgap⟩ := hS (fun n => backWindow (f n) t)
    (fun n => mesh (f n)) hmesh (fun n => window_close (hf n) (hpiv n) ht)
  refine ⟨fun n => (f n).adj,z,fun n => adj_valid (hf n).valid,hz,hq,?_⟩
  have htd : 0 < t + D := by linarith [hD.1]
  have hg : Tendsto (fun n => (pivot (f n) - z n) / mesh (f n))
      atTop (𝓝 (1/(t+D))) := by
    have H := ((tendsto_const_nhds (x := (1:ℝ))).div (hd.const_add t) htd.ne').sub hgap
    rw [sub_zero] at H
    exact H.congr' (Eventually.of_forall fun n => (scaled_gap (hf n) ht (z n)).symm)
  constructor
  · have H := (hg.inv₀ (one_div_ne_zero htd.ne')).sub hd
    rw [one_div,inv_inv,add_sub_cancel_right] at H
    refine H.congr' ?_
    filter_upwards [hg.eventually_ne (one_div_ne_zero htd.ne')] with n hn
    have hx : z n ≠ pivot (f n) := by
      intro he
      simp only [he,sub_self,zero_div,ne_eq,not_true_eq_false] at hn
    rw [inv_frac_eq (hf n) hx, inv_div]
  · have H := (hg.mul hm).div hback (sub_ne_zero.mpr hneq)
    rw [mul_zero,zero_div] at H
    refine H.congr' (Eventually.of_forall fun n => ?_)
    simpa only [Pi.div_apply,div_mul_cancel₀ _ (hf n).small.ne'] using
      (inv_ratio (hf n) (z n) q).symm

end Bianchi51

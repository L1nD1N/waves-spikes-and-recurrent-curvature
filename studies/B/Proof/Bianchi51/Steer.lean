module
public import Bianchi51.Magnify
public import Bianchi32.ChamberTranslate

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

open MeasureTheory

namespace Aim
def shift (k : ℕ) : Basis2 := ⟨1,-(k:ℤ),0,1⟩

theorem shift_valid (k : ℕ) : (shift k).Valid := by simp [Valid,shift]

theorem shift_den (k : ℕ) (x : ℝ) : (shift k).den x = 1 := by simp [shift,den]

theorem shift_frac (k : ℕ) (x : ℝ) : (shift k).frac x = x - k := by
  simp [frac,num,shift,den,sub_eq_add_neg]

variable {f : Basis2}
theorem at_infinity (hf : Standard f) (y : ℝ) :
    Tendsto (fun k : ℕ => f.frac (y-k)) atTop (𝓝 (pivot f)) ∧
    ∀ᶠ k : ℕ in atTop, f.den (y-k) ≠ 0 := by
  have hc := hf.pos
  have hden : Tendsto (fun k : ℕ => f.den (y-k)) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (((f.c:ℝ)*y+f.d-b)/f.c))] with k hk
    unfold den
    linarith only [(div_le_iff₀ hc).mp hk]
  have hev : ∀ᶠ k : ℕ in atTop, f.den (y-k) ≠ 0 :=
    (hden.eventually (eventually_lt_atBot (0:ℝ))).mono fun _ h => ne_of_lt h
  refine ⟨?_,hev⟩
  have h := (hden.inv_tendsto_atBot.div_const (f.c:ℝ)).const_sub (pivot f)
  rw [zero_div,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hev] with k hk
  have he : (f.a:ℝ)*f.d - f.b*f.c = 1 := by exact_mod_cast hf.det
  change pivot f - (f.den (y-k))⁻¹ / (f.c:ℝ) = f.frac (y-k)
  rw [pivot,frac]
  field_simp
  unfold den num
  linear_combination he

theorem target (D : ℝ) (r : ℚ) {p : ℝ} (hp : Nonquad p) {P : ℝ × ℝ → Prop}
    (hP : ∀ᶠ z in 𝓝 ((r:ℝ),p), P z) :
    ∃ (H : Basis2) (t : ℝ), H.Valid ∧ 2 < t ∧ H.den (-D) ≠ 0 ∧ H.den t ≠ 0 ∧
      ∀ᶠ z in 𝓝 (H.frac (-D),H.frac t), P z := by
  obtain ⟨f,hf,hr,_⟩ := standard_matrix r
  let w := f.adj.frac p
  have hw : f.den w ≠ 0 := (hp.frac (adj_valid hf.valid)).den hf.valid
  obtain ⟨hl,hd⟩ := at_infinity hf (-D)
  rw [hr] at hl
  obtain ⟨k,⟨h₁,h₂⟩,h₃⟩ := ((hd.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2-w)))).and
    ((hl.prodMk_nhds (tendsto_const_nhds (x:=p))).eventually hP.eventually_nhds)).exists
  have hs (x : ℝ) : (shift k).den x ≠ 0 := by rw [shift_den]; exact one_ne_zero
  have hwp : f.frac w = p := left_inv hf.valid hp
  refine ⟨f.comp (shift k),w+k,comp_valid hf.valid (shift_valid k),by linarith,?_⟩
  simp only [den_comp _ _ (hs _),frac_comp _ _ (hs _),shift_den,one_mul,
    shift_frac,add_sub_cancel_right,hwp]
  exact ⟨h₁,hw,h₃⟩

end Aim

private theorem den_limit (g : Basis2) {z : ℕ → ℝ} {a : ℝ} (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun n => g.den (z n)) atTop (𝓝 (g.den a)) :=
  (hz.const_mul _).add_const _

private theorem frac_limit (g : Basis2) {z : ℕ → ℝ} {a : ℝ} (hz : Tendsto z atTop (𝓝 a))
    (ha : g.den a ≠ 0) : Tendsto (fun n => g.frac (z n)) atTop (𝓝 (g.frac a)) :=
  ((hz.const_mul (g.a:ℝ)).add_const (g.b:ℝ)).div (den_limit _ hz) ha

/-- Steer the two ordered endpoints into a prescribed open target, while
making the ratio of the two projective denominators arbitrarily small. -/
theorem steer {q : ℝ} {S : Set ℝ} (hq : Nonquad q) (hs : volume S ≠ 0)
    (hn : ∀ x ∈ S, Nonquad x) (r : ℚ) {p ε : ℝ} (hp : Nonquad p) (he : 0 < ε)
    {P : ℝ × ℝ → Prop} (hP : ∀ᶠ z in 𝓝 ((r:ℝ),p), P z) :
    ∃ x ∈ S, ∃ g : Basis2, g.Valid ∧ |g.den x/g.den q| < ε ∧ P (g.frac q,g.frac x) := by
  obtain ⟨D,_,hD⟩ := magnify q hs
  obtain ⟨H,t,hH,ht,hb,hf,hP'⟩ := Aim.target D r hp hP
  obtain ⟨g,z,hg,hz,h₁,h₂,h₃⟩ := hD t ht
  have hpairs := ((frac_limit H h₁ hb).prodMk_nhds (frac_limit H h₂ hf)).eventually hP'
  have hsmall := (h₃.mul ((den_limit H h₂).div (den_limit H h₁) hb)).abs
  rw [zero_mul,abs_zero] at hsmall
  obtain ⟨n,hpn,hsn⟩ := (hpairs.and (hsmall.eventually (gt_mem_nhds he))).exists
  have hq' := hq.den (hg n)
  have hx' := (hn _ (hz n)).den (hg n)
  refine ⟨z n,hz n,H.comp (g n),comp_valid hH (hg n),?_,?_⟩
  · rw [den_comp _ _ hx',den_comp _ _ hq',← div_mul_div_comm]
    exact hsn
  · rw [frac_comp _ _ hq',frac_comp _ _ hx']
    exact hpn

end Bianchi51

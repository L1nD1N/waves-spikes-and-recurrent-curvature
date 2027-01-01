module
public import Bianchi32.ChamberTranslate

@[expose] public section
noncomputable section
namespace Bianchi32.Chamber
open Set Filter Transport Aim
open scoped Topology

namespace Basis2
variable {g : Basis2} {q p C t w : ℝ} {n : ℤ} {u : Center}

def param (g : Basis2) (u : Center) (C x : ℝ) :=
  (u 3-u 2)/(C*height (g.pt x))

def chart (g : Basis2) (n : ℤ) (x : ℝ) := angle n (g.frac x)

theorem unit_eq (g : Basis2) (n : ℤ) {x : ℝ} (hd : g.den x ≠ 0) :
    wave (g.chart n x) = unitDir (g.pt x) := by
  rw [chart,wave_angle,pt,spin_chart _ hd,unitDir_mul (pow_ne_zero _ hd),frac]

theorem chart_cont (g : Basis2) (n : ℤ) {x : ℝ} (hd : g.den x ≠ 0) :
    ContinuousAt (g.chart n) x := by
  have hn : Continuous g.num := by unfold num; fun_prop
  have hv : Continuous g.den := by change Continuous (fun x : ℝ => g.c*x+g.d); fun_prop
  exact (angle_cont n).continuousAt.comp (hn.continuousAt.div hv.continuousAt hd)

private theorem start_eq (hg : g.Valid) (hC : 0 < C) (he : C*height (g.pt q) = u 2)
    (hq : wave (u 1) = unitDir (g.pt q)) {x : ℝ} (hd : g.den x ≠ 0) :
    line (g.chart n x) (u 1) (u 2) (u 3) =
      mulW C (g.leg q x (g.param u C x)) := by
  have hh := g.height_pos hg x
  have hh' := g.height_pos hg q
  rw [line,hq,unit_eq g n hd]
  simp only [leg,param,unitDir,mulW,joint,W.mk.injEq]
  rw [←he]
  refine ⟨?_,?_,?_⟩ <;> field_simp

/-- Turn the simultaneous open-neighborhood assertion into the closed
angular interval and independent shortening interval in the interface. -/
theorem aimed_of_chart (hg : g.Valid) (hgen : Nonquad q)
    (hq : q < -2) (hp' : focus q ∈ Ioo (39/100:ℝ) (41/100))
    (hC : 0 < C) (he : C*height (g.pt q) = u 2)
    (hb : wave (u 1) = unitDir (g.pt q)) (hl : u 2 < u 3)
    (hwin : Window u w (g.chart n (focus q)))
    (hahead : g.param u C (focus q) < q^2) : Aimed u w q := by
  have hd := hgen.focus.den hg
  have h₀ : 0 ≤ g.param u C (focus q) :=
    (div_pos (sub_pos.mpr hl) (mul_pos hC (g.height_pos hg _))).le
  have hs : g.Depart q (focus q) (g.param u C (focus q)) := by
    intro i
    have hh := hwin.2 i
    rw [start_eq hg hC he hb hd,coord_mul] at hh
    exact Or.inl (pos_of_mul_pos_right hh hC.le)
  have hc : ContinuousAt (g.param u C) (focus q) :=
    continuousAt_const.div (continuousAt_const.mul g.height_cont.continuousAt)
      (mul_pos hC (g.height_pos hg _)).ne'
  have path := finite_path hg hgen hq hp' hC hc h₀ hahead hs
  rw [nhds_prod_eq,eventually_prod_iff] at path
  obtain ⟨P,hP,D,hD,hpath⟩ := path
  have hden : Continuous g.den := by change Continuous (fun x : ℝ => g.c*x+g.d); fun_prop
  have hwin' := (g.chart_cont n hd).eventually (window_near hwin)
  obtain ⟨l,r,⟨hl,hr⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hP.and (hwin'.and (hden.continuousAt.eventually_ne hd)))
  obtain ⟨a,hal,ha⟩ := exists_between hl
  obtain ⟨b,hb',hbr⟩ := exists_between hr
  obtain ⟨v,d,⟨hv,hd'⟩,hv'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hD
  have ht (x : ℝ) (hx : x ∈ Icc a b) :
      P x ∧ Window u w (g.chart n x) ∧ g.den x ≠ 0 :=
    hh ⟨hal.trans_le hx.1,hx.2.trans_lt hbr⟩
  refine ⟨C,hC,g.chart n,a,b,ha,hb',?_,?_,d,hd',?_⟩
  · exact fun x hx => (g.chart_cont n (ht x hx).2.2).continuousWithinAt
  · intro x hx
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (ht x hx).2.1
    exact ⟨⟨h₁.le,h₂.le⟩,h₃⟩
  · intro δ hδ x hx
    obtain ⟨hp,_,hn⟩ := ht x hx
    rw [start_eq hg hC he hb hn,unit_eq g n hn]
    exact hpath hp (hv' ⟨hv.trans hδ.1,hδ.2⟩) hδ.1


private theorem ahead {k : ℕ} (hg : g.Valid) (hc : 0 < g.c)
    (ht : Nonquad t) (hk : t+10 < k) (hk' : 1 < (k:ℝ)) (hd : -2*(g.d:ℝ) < k)
    (hq : q = preimage t k) (hq' : q < -2) (hp : 0 < focus q)
    (hl : 0 < u 2) (hu : u 2 < u 3)
    (hlarge : (u 3-u 2)*height (g.pt t)/(u 2) < k)
    (hC : 0 < C) (he : C*height ((g.comp (train k)).pt q) = u 2) :
    (g.comp (train k)).param u C (focus q) < q^2 := by
  let f := g.comp (train k)
  have hf := comp_valid hg (train_valid k)
  have hdq := train_bounds hk
  rw [←hq] at hdq
  have heq : (train k).frac q = t := by
    rw [hq,preimage_eq,left_inv (train_valid k) ht]
  have hb : height (f.pt q) ≤ height (g.pt t) := by
    rw [show f = g.comp (train k) from rfl,height_comp g (train k) hdq.1.ne',heq]
    exact mul_le_of_le_one_left (g.height_pos hg t).le (by nlinarith [hdq.1,hdq.2])
  have h₁ : (k:ℝ) < q^2 * height (f.pt (focus q)) := by
    have h₂ : (k:ℝ) < q^2*((k:ℝ)^2/4) := by
      have hh := mul_lt_mul_of_pos_right (show (4:ℝ) < q^2 by nlinarith)
        (show 0 < (k:ℝ)^2/4 by positivity)
      nlinarith
    exact h₂.trans_le (mul_le_mul_of_nonneg_left (large_forward hc hk' hd hp) (sq_nonneg _))
  apply (div_lt_iff₀ (mul_pos hC (height_pos _ hf (focus q)))).mpr
  apply lt_of_mul_lt_mul_right _ (height_pos _ hf q).le
  calc
    _ ≤ (u 3-u 2)*height (g.pt t) := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu.le)
    _ < k * (u 2) := (div_lt_iff₀ hl).mp hlarge
    _ < q^2 * height (f.pt (focus q)) * (u 2) := mul_lt_mul_of_pos_right h₁ hl
    _ = _ := by
      rw [←he]
      unfold f
      ring

theorem translated {l r : ℝ} (hd : g.a*g.d-g.b*g.c = 1) (hc : 0 < g.c)
    (hl : l < (g.a:ℝ)/g.c) (hr : (g.a:ℝ)/g.c < r)
    (hwin : ∀ x ∈ Ioo l r, Window u w (angle n x))
    (ht : Nonquad t) (hb : wave (u 1) = unitDir (g.pt t))
    (h₁ : 0 < u 2) (h₂ : u 2 < u 3) :
    ∀ᶠ k : ℕ in atTop, Aimed u w (preimage t k) := by
  have hg : g.Valid := by rw [Valid,hd,one_pow]
  have hdet : (g.a:ℝ)*g.d - g.b*g.c = 1 := by exact_mod_cast hd
  have hc' : (0:ℝ) < g.c := by exact_mod_cast hc
  filter_upwards [target g.a g.b g.c g.d t l r hdet hc' hl hr,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (t+10)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-2*(g.d:ℝ))),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((u 3-u 2)*height (g.pt t)/(u 2)))]
    with k htarget hk hk' hd' hlarge
  obtain ⟨hforward,hq,hp⟩ := htarget
  let f := g.comp (train k)
  let q := preimage t k
  have hf : f.Valid := comp_valid hg (train_valid k)
  have hgen : Nonquad q := by
    rw [show q = preimage t k from rfl,preimage_eq]
    exact ht.frac (adj_valid (train_valid k))
  have heq : (train k).frac q = t := by
    rw [show q = preimage t k from rfl,preimage_eq,left_inv (train_valid k) ht]
  let C := (u 2)/height (f.pt q)
  have hC : 0 < C := div_pos h₁ (f.height_pos hf q)
  have he : C * height (f.pt q) = u 2 := div_mul_cancel₀ _ (f.height_pos hf q).ne'
  have ha := ahead hg hc ht hk hk' hd' (show q = preimage t k from rfl) hq
    (by linarith [hp.1]) h₁ h₂ hlarge hC he
  refine aimed_of_chart (n := n) hf hgen hq hp hC he ?_ h₂ ?_ ha
  · have hh : f.frac q = g.frac t := by
      rw [show f = g.comp (train k) from rfl,frac_comp _ _ (hgen.den (train_valid k)),heq]
    rw [hb,←unit_eq g n (ht.den hg),←unit_eq f n (hgen.den hf),chart,chart,hh]
  · have hn := hgen.focus.den (train_valid k)
    apply hwin
    rw [show f = g.comp (train k) from rfl,frac_comp g (train k) hn,train_frac hn]
    exact hforward

end Basis2

/-- Finite aiming for every sufficiently large translate. No
regularity constants or bounds on the number of hits have to be
uniform in the choice of translate. -/
theorem aiming :
    ∃ E : Set ℝ, E.Countable ∧ ∀ (u : Center) (w : ℝ), Good E u → 0 < w →
      ∃ a b c d t l r : ℝ, a*d-b*c=1 ∧ 0 < c ∧ l < a/c ∧ a/c < r ∧
        ∀ᶠ k : ℕ in atTop, Aimed u w (preimage t k) := by
  refine ⟨exceptional,exceptional_countable,?_⟩
  intro u w hu hw
  obtain ⟨n,g,l,r,hd,hc,hl,hr,hwin⟩ := choose_window hu hw
  obtain ⟨m,x,hx,hb⟩ := backward hu.1
  have hg : g.Valid := by rw [Basis2.Valid,hd,one_pow]
  let t := g.adj.frac x
  have ht : Nonquad t := hx.frac (Basis2.adj_valid hg)
  have he : g.frac t = x := Basis2.left_inv hg hx
  have hback : wave (u 1) = unitDir (g.pt t) := by
    rw [←hb,←g.unit_eq m (ht.den hg),Basis2.chart,he]
  refine ⟨g.a,g.b,g.c,g.d,t,l,r,by exact_mod_cast hd,by exact_mod_cast hc,hl,hr,?_⟩
  exact Basis2.translated hd hc hl hr hwin ht hback hu.2.1 hu.2.2.1

end Bianchi32.Chamber

module
public import Nonlinear.Routing
public import Nonlinear.Ban
public import Nonlinear.Avoid

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter
open scoped Topology

/-! Keep the angular endpoints variable on both sides of the special
ray. Unlike a corner shot, this section is strictly interior at the
terminal time. The projective rescaling follows Bianchi32.Chamber. -/

variable {u : Center} {w q t C : ℝ} {g : Basis2} {n : ℤ}

private theorem bounds : (372:ℝ)/100 < target ∧ target < 374/100 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  unfold target
  constructor <;> nlinarith

def Inner (Y : W) : Prop := Inside Y ∧ Y.v < Y.u ∧ Y.v < Y.m

theorem interior_cut (hql : -5/2 < q) (hqr : q < -247/100)
    {p : ℝ} (hl : 372/100 < p) (hr : p < 374/100) :
    Inner (base.leg q p (13/20)) := by
  constructor
  · intro j
    rw [leg_coord]
    cases j <;> norm_num [Bianchi32.coord,pt,base,num,den,spin] <;> nlinarith
  · constructor <;> norm_num [leg,joint,pt,base,num,den,spin] <;> nlinarith

private theorem shot {k : ℕ} (hg : g.Valid) (hc : 0 < g.c)
    (ht : Nonquad t) (hk : t+10 < k) (hk' : 10 < (k:ℝ)) (hd : -2*(g.d:ℝ) < k)
    (hq : q = Aim.preimage t k)
    (hl : 0 < u 2) (hu : u 2 < u 3)
    (hlarge : (u 3-u 2)*height (g.pt t)/(u 2) < k)
    (hC : 0 < C) (he : C*height ((g.comp (train k)).pt q) = u 2) :
    (g.comp (train k)).param u C target < 13/20 := by
  let f := g.comp (train k)
  have hf := comp_valid hg (train_valid k)
  have hdq := train_bounds hk
  rw [←hq] at hdq
  have heq : (train k).frac q = t := by
    rw [hq,Basis2.preimage_eq,left_inv (train_valid k) ht]
  have hb : height (f.pt q) ≤ height (g.pt t) := by
    rw [show f = g.comp (train k) from rfl,height_comp g (train k) hdq.1.ne',heq]
    exact mul_le_of_le_one_left (g.height_pos hg t).le (by nlinarith [hdq.1,hdq.2])
  have h₁ : (k:ℝ) < 13/20 * height (f.pt target) := by
    have hh := large_forward hc (show 1 < (k:ℝ) by linarith) hd (p := target)
      (by linarith [bounds.1])
    change (k:ℝ) < 13/20 * height ((g.comp (train k)).pt target)
    nlinarith
  apply (div_lt_iff₀ (mul_pos hC (height_pos _ hf target))).mpr
  apply lt_of_mul_lt_mul_right _ (height_pos _ hf q).le
  calc
    _ ≤ (u 3-u 2)*height (g.pt t) := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu.le)
    _ < k * (u 2) := (div_lt_iff₀ hl).mp hlarge
    _ < 13/20 * height (f.pt target) * (u 2) := mul_lt_mul_of_pos_right h₁ hl
    _ = _ := by
      rw [←he]
      unfold f
      ring

private theorem forward {a b c d l r : ℝ} (hdet : a*d-b*c=1) (hc : 0 < c)
    (hl : l < a/c) (hr : a/c < r) :
    ∀ᶠ k : ℕ in atTop, 0 < c*((k:ℝ)+Aim.B0 target)+d ∧
      (a*((k:ℝ)+Aim.B0 target)+b)/(c*((k:ℝ)+Aim.B0 target)+d) ∈ Ioo l r := by
  have hpos : 0 < a-l*c := sub_pos.mpr ((lt_div_iff₀ hc).mp hl)
  have hh : Tendsto (fun k : ℕ => (k:ℝ)+Aim.B0 target) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_gt_atTop ((l*d-b)/(a-l*c))),
    hh.eventually (eventually_gt_atTop (-d/c))] with k h₁ h₂
  have hden : 0 < c*((k:ℝ)+Aim.B0 target)+d := by linarith [(div_lt_iff₀ hc).mp h₂]
  refine ⟨hden, (lt_div_iff₀ hden).mpr ?_,lt_trans ?_ hr⟩
  · linarith only [(div_lt_iff₀ hpos).mp h₁]
  · apply (div_lt_div_iff₀ hden hc).mpr
    linarith only [hdet]

private theorem start_eq (hg : g.Valid) (hC : 0 < C) (he : C*height (g.pt q) = u 2)
    (hq : wave (u 1) = unitDir (g.pt q)) {x : ℝ} (hd : g.den x ≠ 0) :
    Transport.line (g.chart n x) (u 1) (u 2) (u 3) =
      mulW C (g.leg q x (g.param u C x)) := by
  have hh := g.height_pos hg x
  have hh' := g.height_pos hg q
  rw [Transport.line,hq,unit_eq g n hd]
  simp only [leg,param,unitDir,mulW,joint,W.mk.injEq]
  rw [←he]
  refine ⟨?_,?_,?_⟩ <;> field_simp

def AimedAt (u : Center) (w : ℝ) : Prop :=
  ∃ (C q : ℝ) (f : ℝ → ℝ), 0 < C ∧ ∀ᶠ p in 𝓝 target,
    ContinuousAt f p ∧ Window u w (f p) ∧ Inner (base.leg q p (13/20)) ∧
    GoodPath (Transport.line (f p) (u 1) (u 2) (u 3)) (wave (f p))
      (mulW C (base.leg q p (13/20))) (unitDir (hp p 0))

private theorem aimed (hg : g.Valid) (hgen : Nonquad q)
    (hql : -5/2 < q) (hqr : q < -247/100) (hC : 0 < C) (he : C*height (g.pt q) = u 2)
    (hb : wave (u 1) = unitDir (g.pt q)) (hd : g.den target ≠ 0)
    (hwin : Window u w (g.chart n target))
    (hahead : g.param u C target < 13/20) : AimedAt u w := by
  have hs : g.Depart q target (g.param u C target) := by
    intro i
    have hh := hwin.2 i
    rw [start_eq hg hC he hb hd,coord_mul] at hh
    exact Or.inl (pos_of_mul_pos_right hh hC.le)
  have hc : ContinuousAt (g.param u C) target :=
    continuousAt_const.div (continuousAt_const.mul g.height_cont.continuousAt)
      (mul_pos hC (g.height_pos hg _)).ne'
  have saf : Safe target :=
    ⟨Ban,target_ok,fun _ _ h hi => ban_step h hi,fun _ h hn => reg_of_not_ban h hn⟩
  have path := corridor hg hc hahead hs (interior_cut hql hqr bounds.1 bounds.2).1
    (no_ties hgen) saf hC
  have hden : Continuous g.den := by change Continuous (fun x : ℝ => g.c*x+g.d); fun_prop
  refine ⟨C,q,g.chart n,hC,?_⟩
  filter_upwards [path, (g.chart_cont n hd).eventually (window_near hwin),
    hden.continuousAt.eventually_ne hd, Ioo_mem_nhds bounds.1 bounds.2] with p hp' hw hd' hc'
  refine ⟨g.chart_cont n hd',hw,interior_cut hql hqr hc'.1 hc'.2,?_⟩
  have hpt : base.pt p = hp p 0 := by simp [pt,base,num,den,spin_one]
  rw [start_eq hg hC he hb hd',unit_eq g n hd',←hpt]
  exact hp'

theorem launch_gate (hu : Good exceptional u) (hw : 0 < w) : AimedAt u w := by
  obtain ⟨n,g,l,r,hd,hc,hl,hr,hwin⟩ := choose_window hu hw
  obtain ⟨m,x,hx,hb⟩ := backward hu.1
  have hg : g.Valid := by rw [Valid,hd,one_pow]
  let t := g.adj.frac x
  have ht : Nonquad t := hx.frac (adj_valid hg)
  have hex : g.frac t = x := left_inv hg hx
  have hback : wave (u 1) = unitDir (g.pt t) := by
    rw [←hb,←g.unit_eq m (ht.den hg),Basis2.chart,hex]
  have hdet : (g.a:ℝ)*g.d - g.b*g.c = 1 := by exact_mod_cast hd
  have hc' : (0:ℝ) < g.c := by exact_mod_cast hc
  have ha := forward hdet hc' hl hr
  have nat : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨k,⟨hpos,hinside⟩,hk,hk',hd',hlarge⟩ := (ha.and ((nat.eventually
    (eventually_gt_atTop (t+10))).and ((nat.eventually (eventually_gt_atTop 10)).and
      ((nat.eventually (eventually_gt_atTop (-2*(g.d:ℝ)))).and
        (nat.eventually (eventually_gt_atTop ((u 3-u 2)*height (g.pt t)/(u 2)))))))).exists
  let f := g.comp (train k)
  let q := Aim.preimage t k
  have hf : f.Valid := comp_valid hg (train_valid k)
  have hgen : Nonquad q := by
    rw [show q = Aim.preimage t k from rfl,Basis2.preimage_eq]
    exact ht.frac (adj_valid (train_valid k))
  have heq : (train k).frac q = t := by
    rw [show q = Aim.preimage t k from rfl,Basis2.preimage_eq,left_inv (train_valid k) ht]
  let C := (u 2)/height (f.pt q)
  have hC : 0 < C := div_pos hu.2.1 (f.height_pos hf q)
  have he : C * height (f.pt q) = u 2 := div_mul_cancel₀ _ (f.height_pos hf q).ne'
  have hs := shot hg hc ht hk hk' hd' (show q = Aim.preimage t k from rfl)
    hu.2.1 hu.2.2.1 hlarge hC he
  have hD : 0 < 1-2*(t-k) := by linarith
  have hql : -5/2 < q := (lt_div_iff₀ hD).mpr (by linarith)
  have hqr : q < -247/100 := (div_lt_iff₀ hD).mpr (by linarith)
  have hn : (train k).den target ≠ 0 := by
    simp only [train,den]
    push_cast
    linarith [bounds.1]
  refine aimed (n := n) hf hgen hql hqr hC he ?_ ?_ ?_ hs
  · have hh : f.frac q = g.frac t := by
      rw [show f = g.comp (train k) from rfl,frac_comp _ _ (hgen.den (train_valid k)),heq]
    rw [hback,←unit_eq g n (ht.den hg),←unit_eq f n (hgen.den hf),Basis2.chart,Basis2.chart,hh]
  · rw [show f = g.comp (train k) from rfl,den_comp g (train k) hn,train_frac hn]
    exact mul_ne_zero hn hpos.ne'
  · apply hwin
    rw [show f = g.comp (train k) from rfl,frac_comp g (train k) hn,train_frac hn]
    exact hinside

end Nonlinear.Gate

module
public import Bianchi32.ChamberPath
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
noncomputable section
namespace Bianchi32.Chamber
open Set Filter Transport Aim
open scoped Topology Real

/-- All the real lifts of the projective boundary chart, decreasing
from π/6 + 2π to π/6 before applying the integral shift. -/
def angle (n : ℤ) (x : ℝ) :=
  π/6 + (π-2*Real.arctan ((2*x+1)/Real.sqrt 3)) + n*(2*π)

theorem angle_cont (n : ℤ) : Continuous (angle n) := by
  unfold angle
  fun_prop

private theorem trig (y : ℝ) :
    Real.sin (2*Real.arctan y) = 2*y / (1+y^2) ∧
    Real.cos (2*Real.arctan y) = (1-y^2) / (1+y^2) := by
  have hc := Real.cos_arctan_pos y
  have hs : Real.sin (Real.arctan y) = y*Real.cos (Real.arctan y) := by
    apply (div_eq_iff hc.ne').mp
    rw [←Real.tan_eq_sin_div_cos,Real.tan_arctan]
  rw [Real.sin_two_mul,Real.cos_two_mul',hs,mul_pow,Real.cos_sq_arctan]
  constructor
  · rw [show 2*(y*Real.cos (Real.arctan y))*Real.cos (Real.arctan y) =
      2*y*Real.cos (Real.arctan y)^2 by ring,Real.cos_sq_arctan]
    ring
  · ring

theorem wave_angle (n : ℤ) (x : ℝ) : wave (angle n x) = unitDir (hp x 0) := by
  let y := (2*x+1)/Real.sqrt 3
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hy : Real.sqrt 3 * y = 2*x+1 := by unfold y; field_simp
  have hz : y^2 = (2*x+1)^2/3 := by unfold y; rw [div_pow,hs]
  have h₁ : 0 < 1+y^2 := by positivity
  have h₂ : 0 < x^2+x+1 := by nlinarith [sq_nonneg (x+1/2)]
  have h₃ : 0 < x*(x+1)+1 := by nlinarith
  have he : height (hp x 0) = (x^2+x+1)/3 := by
    rw [←spin_one,spin_height]
    ring
  have hsin : Real.sin (angle n x) = (x^2+4*x+1)/(2*(x^2+x+1)) := by
    rw [angle,Real.sin_add_int_mul_two_pi,Real.sin_add,Real.sin_pi_div_six,
      Real.cos_pi_div_six,Real.cos_pi_sub,Real.sin_pi_sub,(trig y).1,(trig y).2]
    field_simp [h₃.ne']
    rw [hz]
    linear_combination 2*(x^2+x+1)*hy
  have hcos : Real.sqrt 3 * Real.cos (angle n x) = 3*(x^2-1)/(2*(x^2+x+1)) := by
    rw [angle,Real.cos_add_int_mul_two_pi,Real.cos_add,Real.sin_pi_div_six,
      Real.cos_pi_div_six,Real.cos_pi_sub,Real.sin_pi_sub,(trig y).1,(trig y).2]
    field_simp [h₃.ne']
    rw [hz]
    linear_combination -(x^2+x+1)*(1-(2*x+1)^2/3)*hs - 2*(x^2+x+1)*hy
  rw [wave,hsin,hcos,unitDir,he]
  simp only [ray,mulW,hp,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp [h₃.ne'] <;> ring

def pole (n : ℤ) := π/6 + n*(2*π)

theorem strip (p : ℝ) : ∃ n : ℤ, pole n ≤ p ∧ p < pole n + 2*π := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) p (π/6)
  rw [zsmul_eq_mul] at hn
  exact ⟨n,by unfold pole; linarith [hn.1],by unfold pole; linarith [hn.2]⟩

theorem angle_surj {n : ℤ} {p : ℝ} (hl : pole n < p) (hr : p < pole n + 2*π) :
    ∃ x, angle n x = p := by
  let u := (pole n + π - p)/2
  have h₁ : -(π/2) < u := by unfold u; linarith
  have h₂ : u < π/2 := by unfold u; linarith
  refine ⟨(Real.sqrt 3*Real.tan u-1)/2,?_⟩
  have he : (2*((Real.sqrt 3*Real.tan u-1)/2)+1)/Real.sqrt 3 = Real.tan u := by
    field_simp
    ring
  rw [angle,he,Real.arctan_tan h₁ h₂]
  unfold u pole
  ring


private theorem quadratic_countable (a b c : ℤ) :
    {x : ℝ | (a:ℝ)*x^2+b*x+c = 0 ∧ ¬(a = 0 ∧ b = 0 ∧ c = 0)}.Countable := by
  let S := {x : ℝ | (a:ℝ)*x^2+b*x+c = 0 ∧ ¬(a = 0 ∧ b = 0 ∧ c = 0)}
  change S.Countable
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h]; exact countable_empty
  obtain ⟨he,hn⟩ := hx
  have hh (y : ℝ) (hy : y ∈ S) (hxy : y ≠ x) : (a:ℝ)*(y+x)+b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination hy.1 - he
  have hsub : (S \ {x}).Subsingleton := by
    intro y hy z hz
    by_contra hne
    have h₁ := hh y hy.1 hy.2
    have h₂ := hh z hz.1 hz.2
    have ha : (a:ℝ) = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      linear_combination h₁ - h₂
    have hb : (b:ℝ) = 0 := by simpa [ha] using h₁
    have hc : (c:ℝ) = 0 := by simpa [ha,hb] using he
    exact hn ⟨by exact_mod_cast ha,by exact_mod_cast hb,by exact_mod_cast hc⟩
  apply (hsub.countable.insert x).mono
  intro y hy
  by_cases h : y = x
  · exact Or.inl h
  · exact Or.inr ⟨hy,h⟩

theorem bad_countable : {x : ℝ | ¬ Nonquad x}.Countable := by
  apply (countable_iUnion fun a => countable_iUnion fun b =>
    countable_iUnion fun c => quadratic_countable a b c).mono
  intro x hx
  change ¬ Nonquad x at hx
  unfold Nonquad at hx
  push Not at hx
  obtain ⟨a,b,c,h,h'⟩ := hx
  exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨c,h,fun e => h' e.1 e.2.1 e.2.2⟩⟩⟩

def exceptional := range pole ∪ ⋃ n : ℤ, angle n '' {x : ℝ | ¬ Nonquad x}

theorem exceptional_countable : exceptional.Countable :=
  (countable_range pole).union (countable_iUnion fun n => bad_countable.image (angle n))

theorem backward {p : ℝ} (h : p ∉ exceptional) :
    ∃ (n : ℤ) (x : ℝ), Nonquad x ∧ angle n x = p := by
  obtain ⟨n,hl,hr⟩ := strip p
  have hl' : pole n < p := hl.lt_of_ne (fun he => h (Or.inl ⟨n,he⟩))
  obtain ⟨x,hx⟩ := angle_surj hl' hr
  exact ⟨n,x,by
    by_contra hn
    exact h (Or.inr (mem_iUnion.mpr ⟨n,x,hn,hx⟩)),hx⟩


def Window (u : Center) (w p : ℝ) :=
  p ∈ Ioo (u 0-w) (u 0+w) ∧ Inside (line p (u 1) (u 2) (u 3))

theorem window_near {u : Center} {w p : ℝ} (h : Window u w p) :
    ∀ᶠ θ in 𝓝 p, Window u w θ := by
  apply Eventually.and (Ioo_mem_nhds h.1.1 h.1.2)
  apply walls_eventually
  intro i
  have hc : Continuous (fun θ => coord i (line θ (u 1) (u 2) (u 3))) := by
    simp only [line,coord_joint]
    cases i <;> simp only [coord,wave,ray] <;> fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (h.2 i))

theorem choose_window {u : Center} {w : ℝ} (hu : Good exceptional u) (hw : 0 < w) :
    ∃ (n : ℤ) (g : Basis2) (l r : ℝ),
      g.a*g.d-g.b*g.c = 1 ∧ 0 < g.c ∧ l < (g.a:ℝ)/g.c ∧ (g.a:ℝ)/g.c < r ∧
      ∀ x ∈ Ioo l r, Window u w (angle n x) := by
  have ho : Window u w (u 0) := by
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    intro i
    obtain ⟨hm,hu',hv⟩ := hu.2.2.2
    cases i <;> assumption
  obtain ⟨n,h₁,h₂⟩ := strip (u 0)
  obtain ⟨a₀,v,⟨ha₀,hv⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (window_near ho)
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min hv h₂)
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hp'
  obtain ⟨x,hx⟩ := angle_surj (h₁.trans_lt hp) h₄
  have hv' : Window u w (angle n x) := by
    rw [hx]
    exact hh ⟨by linarith,h₃⟩
  have hx' := ((angle_cont n).continuousAt (x := x)).eventually (window_near hv')
  obtain ⟨l,r,⟨hl,hr⟩,hr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx'
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (hl.trans hr)
  obtain ⟨a,b,he⟩ := q.isCoprime_num_den
  refine ⟨n,⟨q.num,-b,q.den,a⟩,l,r,?_,?_,?_,?_,fun y hy => hr' hy⟩
  · dsimp only
    linear_combination he
  · dsimp only
    exact_mod_cast q.den_pos
  · simpa only [Rat.cast_def,Int.cast_natCast] using hq₁
  · simpa only [Rat.cast_def,Int.cast_natCast] using hq₂

end Bianchi32.Chamber

module
public import Bianchi32.OccCusp
public import Bianchi32.LogVolScale
public import Bianchi32.Segments

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory Transport
open scoped ENNReal Real

/-! Reconstruction of oriented lines. Every point strictly inside the
chamber is timelike, so moving back along the prescribed normalized null
ray first reaches the null cone at a strictly positive height. -/

variable {Y : W} {p q l h : ℝ}

theorem wave_height (p : ℝ) : height (wave p) = 1 :=
  (ray_components _ _).1

theorem wave_square (p : ℝ) : gram (wave p) (wave p) = 0 := by
  rw [wave,(ray_components _ _).2.2.2]
  linear_combination -(Real.cos p)^2/3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num) -
    Real.sin_sq_add_cos_sq p

private theorem scale_square (a : ℝ) (Y : W) :
    gram (mulW a Y) (mulW a Y) = a^2 * gram Y Y := by
  rw [chamber_square,chamber_square]
  unfold mulW
  ring

private theorem gram_flight (Y : W) (p t : ℝ) :
    gram (joint Y (wave p) t) (joint Y (wave p) t) =
      gram Y Y + 2*t*gram Y (wave p) := by
  have he (P : W) : gram (joint Y P t) (joint Y P t) =
      gram Y Y + 2*t*gram Y P + t^2*gram P P := by
    unfold gram X Z height joint
    ring
  rw [he,wave_square,mul_zero,add_zero]

private theorem height_flight (Y : W) (p t : ℝ) :
    height (joint Y (wave p) t) = height Y + t := by
  have he (P : W) : height (joint Y P t) = height Y + t * height P := by
    unfold height joint
    ring
  rw [he,wave_height,mul_one]

private theorem coordinates (Y : W) :
    Y = ⟨X Y + 2*Z Y, -2*X Y-Z Y, 2*height Y+2*X Y⟩ := by
  cases Y
  simp only [W.mk.injEq,X,Z,height]
  refine ⟨?_,?_,?_⟩ <;> ring

private theorem axis_zero (Y : W) (hh : height Y = 0) (hg : 0 ≤ gram Y Y) :
    Y = ⟨0,0,0⟩ := by
  rw [gram,hh] at hg
  have hx : X Y = 0 := by
    nlinarith only [hg,sq_nonneg (X Y + Z Y),sq_nonneg (Z Y),sq_nonneg (X Y)]
  have hz : Z Y = 0 := by rw [hx] at hg; nlinarith
  exact (coordinates Y).trans (by rw [hx,hz,hh]; norm_num)

private theorem before_height (hg : 0 < gram Y Y) (p : ℝ) :
    gram Y Y < 2 * height Y * gram Y (wave p) := by
  by_contra! h
  have he := axis_zero (joint Y (wave p) (-height Y))
    (by rw [height_flight,add_neg_cancel])
    (by rw [gram_flight]; linarith)
  have hy : Y = mulW (height Y) (wave p) := by
    have H (U V : W) (t : ℝ) (h : joint U V (-t) = ⟨0,0,0⟩) :
        U = mulW t V := by
      cases U
      simp only [joint,mulW,W.mk.injEq] at h ⊢
      obtain ⟨h₁,h₂,h₃⟩ := h
      refine ⟨?_,?_,?_⟩ <;> linarith
    exact H _ _ _ he
  have hu := scale_square (height Y) (wave p)
  rw [wave_square,←hy,mul_zero] at hu
  exact hg.ne' hu

/-- Recover a real angle in the principal range for any future null
vector, keeping its height as the coefficient of the normalized ray. -/
theorem wave_of_null (hn : gram Y Y = 0) (hh : 0 < height Y) :
    ∃ q ∈ Ioc (-π) π, mulW (height Y) (wave q) = Y := by
  let z := Complex.mk ((Z Y + X Y/2)/√3) (-X Y/2)
  have hz : ‖z‖ = height Y := by
    apply (sq_eq_sq₀ (norm_nonneg _) hh.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [z,←sq,div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    unfold gram at hn
    linear_combination -hn
  have hc : ‖z‖ * Real.cos z.arg = (Z Y + X Y/2)/√3 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin z.arg = -X Y/2 := Complex.norm_mul_sin_arg z
  rw [hz,eq_div_iff (show √3 ≠ 0 by positivity)] at hc
  rw [hz] at hs
  refine ⟨z.arg,Complex.arg_mem_Ioc _,Eq.trans ?_ (coordinates Y).symm⟩
  simp only [wave,ray,mulW,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem line_of_interior (hm : 0 < Y.m) (hu : 0 < Y.u) (hv : 0 < Y.v) (p : ℝ) :
    ∃ q ∈ Ioc (-π) π, ∃ l : ℝ, 0 < l ∧ l < height Y ∧ line p q l (height Y) = Y := by
  have hh : 0 < height Y := by unfold height; positivity
  have hg := chamber_timelike Y hm.le hu hv.le
  let J := gram Y (wave p)
  have he := before_height hg p
  have hj : 0 < J := pos_of_mul_pos_right (hg.trans he) (by positivity)
  let t := gram Y Y / (2 * J)
  have ht : 0 < t := div_pos hg (by positivity)
  have ht' : t < height Y := (div_lt_iff₀ (by positivity)).mpr (by unfold J; linarith)
  let V := joint Y (wave p) (-t)
  have hV : height V = height Y - t := by unfold V; rw [height_flight]; ring
  have hn : gram V V = 0 := by
    unfold V
    rw [gram_flight]
    change gram Y Y + 2 * (-t) * J = 0
    unfold t
    field_simp
    ring
  obtain ⟨q,hq,hq'⟩ := wave_of_null hn (by linarith)
  refine ⟨q,hq,height V,by linarith,by linarith,?_⟩
  rw [Transport.line,hq',hV,sub_sub_cancel]
  have hid (Y P : W) (t : ℝ) : joint (joint Y P (-t)) P t = Y := by
    cases Y
    simp [joint]
  exact hid _ _ _

theorem strict_line (hl : 0 ≤ l) (hh : l ≤ h)
    (hg : 0 < gram (line p q l h) (line p q l h)) : 0 < l ∧ l < h := by
  rw [Transport.line,gram_flight,scale_square,wave_square,mul_zero,zero_add] at hg
  constructor
  · apply hl.lt_of_ne
    intro he
    rw [←he] at hg
    have hz : gram (mulW 0 (wave q)) (wave p) = 0 := by
      simp [gram,mulW,X,Z,height]
    rw [hz,mul_zero] at hg
    exact lt_irrefl _ hg
  · apply hh.lt_of_ne
    intro he
    rw [he,sub_self,mul_zero,zero_mul] at hg
    exact lt_irrefl _ hg

end Bianchi32.Occ

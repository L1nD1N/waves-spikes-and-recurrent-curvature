module
public import Bianchi32.ChamberAngles

@[expose] public section
noncomputable section
namespace Bianchi32.Chamber.Basis2
open Set Filter Transport Aim
open scoped Topology

/-- Adjugates represent projective inverses also in the odd coset. -/
def adj (g : Basis2) : Basis2 := ⟨g.d,-g.b,-g.c,g.a⟩

def comp (g f : Basis2) : Basis2 :=
  ⟨g.a*f.a+g.b*f.c,g.a*f.b+g.b*f.d,g.c*f.a+g.d*f.c,g.c*f.b+g.d*f.d⟩

/-- The integral matrix for the translation composed with B₀. -/
def train (k : ℕ) : Basis2 := ⟨1+2*(k:ℤ),2+5*(k:ℤ),2,5⟩

variable {g f : Basis2} {x y t q p : ℝ} {k : ℕ}

theorem adj_valid (hg : g.Valid) : g.adj.Valid := by
  simp only [Valid,adj] at *
  linear_combination hg

theorem comp_valid (hg : g.Valid) (hf : f.Valid) : (g.comp f).Valid := by
  simp only [Valid,comp] at *
  linear_combination hg + (g.a*g.d-g.b*g.c)^2*hf

theorem train_valid (k : ℕ) : (train k).Valid := by
  simp only [Valid,train]
  ring

theorem left_inv (hg : g.Valid) (hx : Nonquad x) : g.frac (g.adj.frac x) = x := by
  have hh := adj_valid hg
  have h₁ := hx.den hh
  have h₂ := (hx.frac hh).den hg
  apply (div_eq_iff h₂).mpr
  rw [num,den,frac]
  field_simp
  simp only [adj,num,den]
  push_cast
  ring

theorem num_comp (g f : Basis2) (h : f.den x ≠ 0) :
    (g.comp f).num x = f.den x * g.num (f.frac x) := by
  rw [num,num,frac,mul_add,mul_left_comm, mul_div_cancel₀ _ h]
  simp only [num,den,comp]
  push_cast
  ring

theorem den_comp (g f : Basis2) (h : f.den x ≠ 0) :
    (g.comp f).den x = f.den x * g.den (f.frac x) := by
  rw [den,den.eq_def g,frac,mul_add,mul_left_comm,mul_div_cancel₀ _ h]
  simp only [num,den,comp]
  push_cast
  ring

theorem frac_comp (g f : Basis2) (h : f.den x ≠ 0) :
    (g.comp f).frac x = g.frac (f.frac x) := by
  rw [frac,num_comp g f h,den_comp g f h,mul_div_mul_left _ _ h]
  rfl

theorem height_comp (g f : Basis2) (h : f.den x ≠ 0) :
    height ((g.comp f).pt x) = f.den x^2 * height (g.pt (f.frac x)) := by
  rw [pt,spin_height,num_comp g f h,den_comp g f h,pt,spin_height]
  ring

theorem preimage_eq (t : ℝ) (k : ℕ) : preimage t k = (train k).adj.frac t := by
  simp only [Aim.preimage,train,adj,frac,num,den]
  push_cast
  congr 1 <;> ring

theorem train_frac {x : ℝ} (h : (train k).den x ≠ 0) :
    (train k).frac x = k + B0 x := by
  have hh : 2*x+5 ≠ 0 := by simpa [train,den] using h
  simp only [train,frac,num,den,B0]
  push_cast
  field_simp
  ring

theorem train_bounds (hk : t+10 < k) :
    0 < (train k).den (preimage t k) ∧ (train k).den (preimage t k) < 1 := by
  let q := preimage t k
  have h : 0 < 1-2*(t-k) := by linarith
  have e : (train k).den q * (1-2*(t-k)) = 1 := by
    have hu : q * (1-2*(t-k)) = 5*(t-k)-2 := div_mul_cancel₀ _ h.ne'
    simp only [train,den]
    push_cast
    linear_combination 2*hu
  constructor
  · apply pos_of_mul_pos_left (show 0 < (train k).den q * (1-2*(t-k)) by rw [e]; norm_num) h.le
  · apply lt_of_mul_lt_mul_right _ h.le
    change (train k).den q * _ < _
    rw [e]
    linarith

theorem lower_height (g : Basis2) (p : ℝ) : (g.den p)^2/4 ≤ height (g.pt p) := by
  rw [pt,spin_height]
  nlinarith only [sq_nonneg (2*g.num p + g.den p)]

theorem large_forward (hc : 0 < g.c) (hk : 1 < (k:ℝ)) (hd : -2*(g.d:ℝ) < k)
    (hp' : 0 < p) :
    (k:ℝ)^2/4 ≤ height ((g.comp (train k)).pt p) := by
  have h₁ : 5 ≤ (train k).den p := by
    simp only [train,den]
    push_cast
    linarith
  have h₂ : (k:ℝ) < (train k).frac p := by
    rw [train_frac (show (train k).den p ≠ 0 by linarith)]
    exact lt_add_of_pos_right _ (div_pos (by linarith) (by linarith))
  have h₃ : (k:ℝ)/2 < g.den ((train k).frac p) := by
    have hcc : (1:ℝ) ≤ g.c := by exact_mod_cast (show 1 ≤ g.c by omega)
    rw [den]
    linarith [le_mul_of_one_le_left (show 0 ≤ (train k).frac p by linarith) hcc]
  have h₄ : (k:ℝ) ≤ (g.comp (train k)).den p := by
    rw [den_comp _ _ (show (train k).den p ≠ 0 by linarith)]
    linarith only [hk,h₃,mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ g.den ((train k).frac p) by linarith)]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h₄ 2)
    (by norm_num)).trans ((g.comp (train k)).lower_height p)

end Bianchi32.Chamber.Basis2

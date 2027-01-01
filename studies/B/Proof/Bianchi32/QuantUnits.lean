module
public import Bianchi32.QuantJet
public import Bianchi32.CoIdeal

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

theorem unit_XZ {P : W} (h : unit P) :
    |X P| ≤ 2 ∧ |Z P| ≤ 2 ∧ P = ray (X P) (Z P) := by
  have he := gram_sq_eq_height_sub P
  rw [h.1,h.2] at he
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    constructor <;> nlinarith only [he,sq_nonneg (X P+2*Z P),sq_nonneg (X P+2),sq_nonneg (X P-2)]
  · rw [abs_le]
    constructor <;> nlinarith only [he,sq_nonneg (Z P+2*X P),sq_nonneg (Z P+2),sq_nonneg (Z P-2)]
  · cases P with
    | mk m u v =>
      have hh := h.1
      simp only [W.mk.injEq,ray,X,Z,height] at hh ⊢
      exact ⟨by ring,by ring,by linarith⟩

theorem unit_size {P : W} (h : unit P) : limW P 10 := by
  obtain ⟨hx,hz,he⟩ := unit_XZ h
  intro i
  rw [he]
  cases i <;> simp only [coord,ray,abs_le] <;> constructor <;>
    linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem rot_size {P : W} (h : unit P) : limW (rot P) 30 := by
  have hm : |P.m| ≤ 10 := unit_size h .frame1
  have hu : |P.u| ≤ 10 := unit_size h .frame3
  intro i
  cases i <;> simp only [coord,rot,abs_le] <;> constructor <;>
    linarith only [(abs_le.mp hm).1,(abs_le.mp hm).2,(abs_le.mp hu).1,(abs_le.mp hu).2]

theorem unit_incident {P : W} (h : unit P) {i : Wall} (hi : coord i P < 0) :
    1/3 ≤ height (reflect i P) ∧ height (reflect i P) ≤ 1 := by
  obtain ⟨hx,_,he⟩ := unit_XZ h
  rw [he] at hi ⊢
  exact doppler i _ _ (abs_le.mp hx).1 hi

theorem coord_scale (i : Wall) (t : ℝ) (P : W) : coord i (mulW t P) = t*coord i P := by
  cases i <;> rfl

theorem V_size {e : Jet} (h : unit e.P) : limW e.V (30*|e.a|) := by
  intro i
  rw [Jet.V,coord_scale,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (rot_size h i) (abs_nonneg _)

theorem support_upper {e : Jet} {T : ℝ} (h : unit e.P) (hy : limW e.Y (200*T)) :
    e.j ≤ 1000*T := by
  obtain ⟨hx,hz,he⟩ := unit_XZ h
  have hm : |e.Y.m| ≤ 200*T := hy .frame1
  have hu : |e.Y.u| ≤ 200*T := hy .frame3
  have hv : |e.Y.v| ≤ 200*T := hy .curvature
  rw [Jet.j,J,he,support_formula]
  have h₁ := mul_le_mul (show 2-Z e.P ≤ 4 by linarith [(abs_le.mp hz).1])
    hm (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (show 4+X e.P ≤ 6 by linarith [(abs_le.mp hx).2])
    hu (abs_nonneg _) (by norm_num)
  linarith only [h₁,h₂,(abs_le.mp hv).2,hv,abs_nonneg e.Y.v,
    mul_le_mul_of_nonneg_left (le_abs_self e.Y.m) (by linarith [(abs_le.mp hz).2] : 0 ≤ 2-Z e.P),
    mul_le_mul_of_nonneg_left (le_abs_self e.Y.u) (by linarith [(abs_le.mp hx).1] : 0 ≤ 4+X e.P)]

theorem support_lower {e : Jet} {s : ℝ} (h : unit e.P)
    (hs : 0 ≤ s) (hy : Free.Above s e.Y) : s/2 ≤ e.j := by
  obtain ⟨hx,hz,he⟩ := unit_XZ h
  rw [Jet.j,J,he,support_formula]
  have hm : s ≤ e.Y.m := hy .frame1
  have hu : s ≤ e.Y.u := hy .frame3
  have hv : s ≤ e.Y.v := hy .curvature
  linarith only [hv,
    mul_nonneg (by linarith [(abs_le.mp hz).2] : 0 ≤ 2-Z e.P) (hs.trans hm),
    mul_nonneg (by linarith [(abs_le.mp hx).1] : 0 ≤ 4+X e.P) (hs.trans hu)]

end Bianchi32.Quant


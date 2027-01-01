module
public import Bianchi32.Central
public import Bianchi32.CoIdeal
public import Bianchi32.QuantJet

@[expose] public section
noncomputable section
namespace Bianchi32.Central
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport
open scoped Real Topology

open Co Quant

/-! Exact angular variations in the logarithmic section and their
decomposition in the moving frame. -/

variable {p q l : ℝ → ℝ} {a b m x : ℝ}

theorem wave_deriv (hp : HasDerivAt p a x) (i : Wall) :
    HasDerivAt (fun y => coord i (wave (p y))) (a/√3 * coord i (rot (wave (p x)))) x := by
  have hx := hp.sin.const_mul (-2)
  have hz := (hp.cos.const_mul (√3)).add hp.sin
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  cases i
  · convert hx.add (hz.const_mul 2) using 1 <;> try rfl
    simp only [coord,wave,ray,Co.rot]
    field_simp
    linear_combination a * Real.sin (p x) * hr
  · convert (hx.const_mul (-2)).sub hz using 1 <;> try rfl
    simp only [coord,wave,ray,Co.rot]
    field_simp
    linear_combination -a * Real.sin (p x) * hr
  · convert (hx.const_mul 2).const_add 2 using 1 <;> try rfl
    simp only [coord,wave,ray,Co.rot]
    field_simp
    ring

def sectionU (p q l h m b a : ℝ) :=
  plus (plus (mulW m (minus (wave q) (wave p))) (mulW (l*b) (rot (wave q))))
    (mulW ((h-l)*a) (rot (wave p)))

theorem line_deriv (hp : HasDerivAt p a x) (hq : HasDerivAt q b x) (hl : HasDerivAt l m x)
    (h : ℝ) (i : Wall) :
    HasDerivAt (fun y => coord i (Transport.line (p y) (q y) (l y) h))
      (coord i (sectionU (p x) (q x) (l x) h m (b/√3) (a/√3))) x := by
  have H := (hl.mul (wave_deriv hq i)).add ((hl.const_sub h).mul (wave_deriv hp i))
  have he (y : ℝ) : coord i (Transport.line (p y) (q y) (l y) h) =
      l y * coord i (wave (q y)) + (h-l y) * coord i (wave (p y)) := by
    cases i <;> rfl
  simp only [he]
  convert H using 1
  cases i <;> simp only [coord,sectionU,plus,minus,mulW] <;> ring

theorem unit_deriv {f : ℝ → Data} (hp : HasDerivAt p a x)
    (he : ∀ᶠ y in 𝓝 x, Free.unitVel (orbit (f y).val 0) = wave (p y)) :
    Free.alpha f x = a/√3 := by
  have hu (i : Wall) : deriv (Free.unitVelocity f i) x = a/√3 * coord i (rot (wave (p x))) := by
    apply HasDerivAt.deriv
    refine (wave_deriv hp i).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    exact congrArg (coord i) hy
  have hd : Free.unitTangent f x = mulW (a/√3) (rot (wave (p x))) := by
    rw [Free.unitTangent,hu,hu,hu]
    rfl
  rw [Free.alpha,hd,he.self_of_nhds,gram_mulW_left,gram_rot_unit _ (unit_wave _)]
  ring

theorem jet_deriv {f : ℝ → Data} {T h : ℝ}
    (hp : HasDerivAt p a x) (hq : HasDerivAt q b x) (hl : HasDerivAt l m x)
    (he : ∀ᶠ y in 𝓝 x, walls (orbit (f y).val 0) =
      mulW T (Transport.line (p y) (q y) (l y) h)) :
    (jet f x).U = mulW T (sectionU (p x) (q x) (l x) h m (b/√3) (a/√3)) := by
  have hd (i : Wall) : deriv (Free.position f 0 i) x =
      T * coord i (sectionU (p x) (q x) (l x) h m (b/√3) (a/√3)) := by
    apply HasDerivAt.deriv
    refine ((line_deriv hp hq hl h i).const_mul T).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    change coord i (walls (orbit (f y).val 0)) = _
    rw [hy]
    cases i <;> rfl
  simp only [jet,hd]
  rfl

theorem line_square (p q l h : ℝ) :
    gram (Transport.line p q l h) (Transport.line p q l h) =
      2*(h-l)*(l*gram (wave q) (wave p)) := by
  rw [Transport.line,gram_joint_self,gram_mulW_left,gram_mulW_right,gram_mulW_left,
    Occ.wave_square,Occ.wave_square]
  ring

namespace Pencil

variable {O : Set Data} {d : Data} {s δ ε : ℝ} (P : Pencil O d s δ ε)

theorem smoothAt (hx : |x| ≤ ε) : Smooth P.f x :=
  (P.smooth x hx).of_le le_top

theorem inner (hx : |x| ≤ ε) : 0 < gram (wave P.q) (wave (P.p+x)) := by
  let Y := walls (orbit (P.f x).val 0)
  have hm : 9 ≤ Y.m := P.clear _ hx .frame1
  have hu : 9 ≤ Y.u := P.clear _ hx .frame3
  have hv : 9 ≤ Y.v := P.clear _ hx .curvature
  have hg : 0 < gram Y Y := chamber_timelike _ (by linarith) (by linarith) (by linarith)
  unfold Y at hg
  rw [P.logs x hx,line_square] at hg
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_right hg (mul_nonneg (by norm_num) (sub_nonneg.mpr P.lt.le))) P.pos.le

theorem j_pos (hx : |x| ≤ ε) : 0 < (jet P.f x).j := by
  change 0 < J (walls (orbit (P.f x).val 0)) (Free.unitVel (orbit (P.f x).val 0))
  rw [P.logs x hx,P.unit x hx,J_line]
  exact mul_pos P.pos (P.inner hx)

theorem jet_a (hx : |x| < ε) : (jet P.f x).a = 1/√3 := by
  refine unit_deriv (f := P.f) ((hasDerivAt_id' x).const_add P.p) ?_
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact P.unit y (le_of_lt hy)

theorem jet_U (hx : |x| < ε) :
    (jet P.f x).U = sectionU (P.p+x) P.q P.lam P.h 0 0 (1/√3) := by
  have he : ∀ᶠ y in 𝓝 x, walls (orbit (P.f y).val 0) =
      mulW 1 (Transport.line (P.p+y) P.q P.lam P.h) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact (P.ray y (le_of_lt hy)).1
  have hd := jet_deriv ((hasDerivAt_id' x).const_add P.p) (hasDerivAt_const x P.q)
    (hasDerivAt_const x P.lam) he
  simpa only [zero_div,mulW,one_mul] using hd

theorem jet_u (hx : |x| < ε) : (jet P.f x).u = 0 := by
  have hY : (jet P.f x).Y = _ := P.logs x hx.le
  have hP : (jet P.f x).P = _ := P.unit x hx.le
  rw [Jet.u,hY,hP,P.jet_U hx,sectionU,eta_line _ _ _ _ _ _ _ P.pos.ne' (P.inner hx.le).ne']
  simp

theorem jet_v (hx : |x| < ε) : (jet P.f x).v = 0 := by
  have hY : (jet P.f x).Y = _ := P.logs x hx.le
  have hP : (jet P.f x).P = _ := P.unit x hx.le
  rw [Jet.v,hY,hP,P.jet_U hx,P.jet_a hx,sectionU,
    beta_line _ _ _ _ _ _ _ P.pos.ne' (P.inner hx.le).ne']
  simp

theorem jet_b (hx : |x| < ε) : (jet P.f x).b = 0 := by
  simp [Jet.b,P.jet_u hx,P.jet_v hx]

end Pencil
end Bianchi32.Central

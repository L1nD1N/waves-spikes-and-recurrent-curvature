module
public import Bianchi32.Coframe

@[expose] public section
noncomputable section
namespace Bianchi32.Co
open Transport Chamber

theorem mulW_mulW (s t : ℝ) (a : W) : mulW s (mulW t a) = mulW (s * t) a := by
  simp only [mulW, W.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem mulW_one (a : W) : mulW 1 a = a := by
  rcases a with ⟨m, u, v⟩
  simp only [mulW, W.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem mulW_plus (t : ℝ) (a b : W) :
    mulW t (plus a b) = plus (mulW t a) (mulW t b) := by
  simp only [mulW, plus, W.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem minus_plus_cancel_right (a b : W) : minus (plus a b) b = a := by
  rcases a with ⟨am, au, av⟩
  simp only [minus, plus, W.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem joint_eq_plus_mulW (a b : W) (t : ℝ) :
    joint a b t = plus a (mulW t b) := by
  simp only [joint, plus, mulW]

theorem height_plus (a b : W) : height (plus a b) = height a + height b := by
  simp only [height, plus]; ring

theorem height_minus (a b : W) : height (minus a b) = height a - height b := by
  simp only [height, minus]; ring

theorem height_mulW (t : ℝ) (a : W) : height (mulW t a) = t * height a := by
  simp only [height, mulW]; ring

theorem height_joint (a b : W) (t : ℝ) :
    height (joint a b t) = height a + t * height b := by
  simp only [height, joint]; ring

theorem height_rot (P : W) : height (rot P) = 0 := by
  simp only [height, rot]; ring

theorem gram_symm (a b : W) : gram a b = gram b a := by
  simp only [gram]; ring

theorem gram_plus_left (a b c : W) : gram (plus a b) c = gram a c + gram b c := by
  simp only [gram, height, X, Z, plus]; ring

theorem gram_plus_right (a b c : W) : gram a (plus b c) = gram a b + gram a c := by
  simp only [gram, height, X, Z, plus]; ring

theorem gram_minus_left (a b c : W) : gram (minus a b) c = gram a c - gram b c := by
  simp only [gram, height, X, Z, minus]; ring

theorem gram_minus_right (a b c : W) : gram a (minus b c) = gram a b - gram a c := by
  simp only [gram, height, X, Z, minus]; ring

theorem gram_mulW_left (t : ℝ) (a b : W) : gram (mulW t a) b = t * gram a b := by
  simp only [gram, height, X, Z, mulW]; ring

theorem gram_mulW_right (t : ℝ) (a b : W) : gram a (mulW t b) = t * gram a b := by
  simp only [gram, height, X, Z, mulW]; ring

theorem gram_joint_left (a b c : W) (t : ℝ) :
    gram (joint a b t) c = gram a c + t * gram b c := by
  simp only [gram, height, X, Z, joint]; ring

theorem gram_joint_right (a b c : W) (t : ℝ) :
    gram a (joint b c t) = gram a b + t * gram a c := by
  simp only [gram, height, X, Z, joint]; ring

theorem gram_joint_self (a b : W) (t : ℝ) :
    gram (joint a b t) (joint a b t) =
      gram a a + 2 * t * gram a b + t ^ 2 * gram b b := by
  rw [gram_joint_left, gram_joint_right, gram_joint_right, gram_symm b a]
  ring

theorem rot_mulW (t : ℝ) (a : W) : rot (mulW t a) = mulW t (rot a) := by
  simp only [rot, mulW, W.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem gram_rot_formula (a b : W) :
    gram a (rot b) = (Z b * X a - X b * Z a) / 2 := by
  simp only [gram, height, X, Z, rot]; ring

theorem gram_eq_height_sub (a b : W) :
    height a * height b - gram a b =
      (2 * X a * X b + X a * Z b + Z a * X b + 2 * Z a * Z b) / 6 := by
  simp only [gram]; ring

theorem gram_sq_eq_height_sub (a : W) :
    height a ^ 2 - gram a a = (X a ^ 2 + X a * Z a + Z a ^ 2) / 3 := by
  simp only [gram]; ring

theorem gram_rot_self_orth (P : W) : gram (rot P) P = 0 := by
  rw [gram_symm, gram_rot_formula]; ring

theorem gram_self_rot_orth (P : W) : gram P (rot P) = 0 := by
  rw [gram_rot_formula]; ring

theorem gram_rot_rot (P Q : W) :
    gram (rot P) (rot Q) = 3 * (gram P Q - height P * height Q) := by
  simp only [gram, height, X, Z, rot]; ring

theorem gram_rot_self (P : W) :
    gram (rot P) (rot P) = 3 * (gram P P - height P ^ 2) := by
  rw [gram_rot_rot]; ring

theorem gram_rot_unit (P : W) (hp : unit P) : gram (rot P) (rot P) = -3 := by
  rw [gram_rot_self, hp.1, hp.2]; ring

theorem gram_rot_skew (P Q : W) : gram (rot P) Q = -gram P (rot Q) := by
  rw [gram_symm (rot P) Q, gram_rot_formula, gram_rot_formula]; ring

theorem gram_rot_lagrange (P Q : W) :
    gram (rot Q) P * gram Q (rot P) =
      3 * ((height Q * height P - gram Q P) ^ 2 -
        (height Q ^ 2 - gram Q Q) * (height P ^ 2 - gram P P)) := by
  rw [gram_symm (rot Q) P, gram_rot_formula, gram_rot_formula,
    gram_eq_height_sub, gram_sq_eq_height_sub, gram_sq_eq_height_sub]
  ring

theorem gram_rot_unit_det (P Q : W) (hp : unit P) (hq : unit Q) :
    gram (rot Q) P * gram Q (rot P) - gram Q P * gram (rot Q) (rot P) =
      -3 * gram Q P := by
  rw [gram_rot_lagrange, gram_rot_rot, hp.1, hp.2, hq.1, hq.2]
  ring

theorem m_eq_XZ (a : W) : a.m = 2 * Z a + X a := by
  simp only [X, Z]; ring

theorem u_eq_XZ (a : W) : a.u = -2 * X a - Z a := by
  simp only [X, Z]; ring

theorem v_eq_hX (a : W) : a.v = 2 * (height a + X a) := by
  simp only [height, X]; ring

theorem rot_m_eq (a : W) : (rot a).m = 3 * X a := by
  simp only [rot, X]; ring

theorem rot_u_eq (a : W) : (rot a).u = 3 * Z a := by
  simp only [rot, Z]; ring

theorem rot_v_eq (a : W) : (rot a).v = -2 * (2 * Z a + X a) := by
  simp only [rot, X, Z]; ring

theorem coord_m_decomp (P D : W) :
    (height P ^ 2 - gram P P) * D.m =
      P.m * (height D * height P - gram D P) - (rot P).m / 3 * gram D (rot P) := by
  rw [gram_sq_eq_height_sub, gram_eq_height_sub, gram_rot_formula,
    m_eq_XZ D, m_eq_XZ P, rot_m_eq P]
  ring

theorem coord_u_decomp (P D : W) :
    (height P ^ 2 - gram P P) * D.u =
      P.u * (height D * height P - gram D P) - (rot P).u / 3 * gram D (rot P) := by
  rw [gram_sq_eq_height_sub, gram_eq_height_sub, gram_rot_formula,
    u_eq_XZ D, u_eq_XZ P, rot_u_eq P]
  ring

theorem coord_v_decomp (P D : W) :
    (height P ^ 2 - gram P P) * D.v =
      2 * (height P ^ 2 - gram P P) * height D +
        (P.v - 2 * height P) * (height D * height P - gram D P) -
        (rot P).v / 3 * gram D (rot P) := by
  rw [gram_sq_eq_height_sub, gram_eq_height_sub, gram_rot_formula,
    v_eq_hX D, v_eq_hX P, rot_v_eq P]
  ring

theorem eq_of_height_gram (P U V : W) (hp : unit P)
    (hh : height U = height V)
    (hP : gram U P = gram V P)
    (hR : gram U (rot P) = gram V (rot P)) :
    U = V := by
  have hm := coord_m_decomp P (minus U V)
  have hu := coord_u_decomp P (minus U V)
  have hv := coord_v_decomp P (minus U V)
  have hhd : height (minus U V) = 0 := by rw [height_minus, hh, sub_self]
  have hPd : gram (minus U V) P = 0 := by rw [gram_minus_left, hP, sub_self]
  have hRd : gram (minus U V) (rot P) = 0 := by rw [gram_minus_left, hR, sub_self]
  simp only [hp.1, hp.2, hhd, hPd, hRd, one_pow, sub_zero, one_mul,
    zero_mul, mul_zero, sub_self, add_zero] at hm hu hv
  rcases U with ⟨um, uu, uv⟩
  rcases V with ⟨vm, vu, vv⟩
  simp only [minus, W.mk.injEq] at hm hu hv ⊢
  exact ⟨sub_eq_zero.mp hm, sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩

theorem height_tangent (Y P : W) (η b θ : ℝ) :
    height (tangent Y P η b θ) = η * height Y + θ * height P := by
  unfold tangent
  rw [height_plus, height_plus, height_mulW, height_mulW, height_mulW, height_rot]
  ring

theorem gram_tangent_P (Y P : W) (η b θ : ℝ) :
    gram (tangent Y P η b θ) P = η * J Y P + θ * gram P P := by
  unfold tangent J
  rw [gram_plus_left, gram_plus_left, gram_mulW_left, gram_mulW_left, gram_mulW_left,
    gram_rot_self_orth]
  ring

theorem gram_tangent_rot (Y P : W) (η b θ : ℝ) :
    gram (tangent Y P η b θ) (rot P) =
      η * gram Y (rot P) + b * gram (rot P) (rot P) := by
  unfold tangent
  rw [gram_plus_left, gram_plus_left, gram_mulW_left, gram_mulW_left, gram_mulW_left,
    gram_self_rot_orth]
  ring

theorem tangent_decomp (P Y U : W) (hp : unit P) (hj : J Y P ≠ 0) :
    U = tangent Y P (eta Y P U) (transv Y P U) (height U - eta Y P U * height Y) := by
  apply eq_of_height_gram P _ _ hp
  · rw [height_tangent, hp.1]
    ring
  · rw [gram_tangent_P, hp.2, mul_zero, add_zero]
    unfold eta
    exact (div_mul_cancel₀ _ hj).symm
  · rw [gram_tangent_rot, gram_rot_unit P hp]
    unfold transv
    ring

theorem exists_tangent (P Y U : W) (hp : unit P) (hj : J Y P ≠ 0) :
    ∃ θ : ℝ, U = tangent Y P (eta Y P U) (transv Y P U) θ :=
  ⟨height U - eta Y P U * height Y, tangent_decomp P Y U hp hj⟩

theorem eta_tangent (P Y : W) (η b θ : ℝ) (hp : unit P) (hj : J Y P ≠ 0) :
    eta Y P (tangent Y P η b θ) = η := by
  unfold eta
  rw [gram_tangent_P, hp.2]
  field_simp; ring

theorem transv_tangent (P Y : W) (η b θ : ℝ) (hp : unit P) (hj : J Y P ≠ 0) :
    transv Y P (tangent Y P η b θ) = b := by
  unfold transv
  rw [eta_tangent P Y η b θ hp hj, gram_tangent_rot, gram_rot_unit P hp]
  ring

theorem theta_tangent (P Y : W) (η b θ : ℝ) (hp : unit P) (hj : J Y P ≠ 0) :
    height (tangent Y P η b θ) - eta Y P (tangent Y P η b θ) * height Y = θ := by
  rw [height_tangent, hp.1, eta_tangent P Y η b θ hp hj]
  ring

theorem J_free (P Y : W) (t : ℝ) (hp : unit P) :
    J (joint Y P t) P = J Y P := by
  unfold J
  rw [gram_joint_left, hp.2]
  ring

theorem back_free (P Y : W) (t : ℝ) (hp : unit P) (hj : J Y P ≠ 0) :
    back (joint Y P t) P = back Y P + t := by
  unfold back
  rw [gram_joint_self, hp.2, J_free P Y t hp]
  rw [show gram Y P = J Y P from rfl]
  field_simp; ring

theorem gram_freeU_P (P U : W) (α t t' : ℝ) (hp : unit P) :
    gram (freeU P U α t t') P = gram U P := by
  unfold freeU
  rw [gram_plus_left, gram_joint_left, gram_mulW_left, gram_rot_self_orth, hp.2]
  ring

theorem gram_freeU_rot (P U : W) (α t t' : ℝ) (hp : unit P) :
    gram (freeU P U α t t') (rot P) = gram U (rot P) - 3 * t * α := by
  unfold freeU
  rw [gram_plus_left, gram_joint_left, gram_mulW_left, gram_rot_unit P hp, gram_self_rot_orth]
  ring

theorem eta_free (P Y U : W) (α t t' : ℝ) (hp : unit P) :
    eta (joint Y P t) P (freeU P U α t t') = eta Y P U := by
  unfold eta
  rw [gram_freeU_P P U α t t' hp, J_free P Y t hp]

theorem transv_free (P Y U : W) (α t t' : ℝ) (hp : unit P) :
    transv (joint Y P t) P (freeU P U α t t') = transv Y P U + t * α := by
  unfold transv
  rw [eta_free P Y U α t t' hp, gram_joint_left, gram_self_rot_orth,
    gram_freeU_rot P U α t t' hp]
  ring

theorem beta_free (P Y U : W) (α t t' : ℝ) (hp : unit P) (hj : J Y P ≠ 0) :
    beta (joint Y P t) P (freeU P U α t t') α = beta Y P U α := by
  unfold beta
  rw [transv_free P Y U α t t' hp, back_free P Y t hp hj, J_free P Y t hp]
  ring

theorem reflect_mulW (i : Wall) (t : ℝ) (a : W) :
    reflect i (mulW t a) = mulW t (reflect i a) := by
  cases i <;> simp only [reflect, mulW, W.mk.injEq] <;> (repeat' first | apply And.intro | trivial | ring)

theorem reflect_plus (i : Wall) (a b : W) :
    reflect i (plus a b) = plus (reflect i a) (reflect i b) := by
  cases i <;> simp only [reflect, plus, W.mk.injEq] <;> (repeat' first | apply And.intro | trivial | ring)

theorem reflect_minus (i : Wall) (a b : W) :
    reflect i (minus a b) = minus (reflect i a) (reflect i b) := by
  cases i <;> simp only [reflect, minus, W.mk.injEq] <;> (repeat' first | apply And.intro | trivial | ring)

theorem unit_refP (i : Wall) (P : W) (hp : unit P) (hd : height (reflect i P) ≠ 0) :
    unit (refP i P) := by
  unfold unit refP unitDir
  constructor
  · rw [height_mulW]
    field_simp
  · rw [gram_mulW_left, gram_mulW_right, (mirrors i P P).1, hp.2]
    ring

theorem height_reflect_frame1 (a : W) : height (reflect .frame1 a) = height a := by
  simp only [height, reflect]; ring

theorem height_reflect_frame3 (a : W) : height (reflect .frame3 a) = height a := by
  simp only [height, reflect]; ring

theorem reflect_rot_frame1 (P : W) :
    reflect .frame1 (rot P) = mulW (-1) (rot (reflect .frame1 P)) := by
  simp only [reflect, rot, mulW, W.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem reflect_rot_frame3 (P : W) :
    reflect .frame3 (rot P) = mulW (-1) (rot (reflect .frame3 P)) := by
  simp only [reflect, rot, mulW, W.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem reflect_rot_curvature_coords (P : W) :
    height (reflect .curvature P) * (reflect .curvature (rot P)).m +
      height P * (rot (reflect .curvature P)).m -
      height (reflect .curvature (rot P)) * (reflect .curvature P).m = -8 * gram P P ∧
    height (reflect .curvature P) * (reflect .curvature (rot P)).u +
      height P * (rot (reflect .curvature P)).u -
      height (reflect .curvature (rot P)) * (reflect .curvature P).u = 4 * gram P P ∧
    height (reflect .curvature P) * (reflect .curvature (rot P)).v +
      height P * (rot (reflect .curvature P)).v -
      height (reflect .curvature (rot P)) * (reflect .curvature P).v = 0 := by
  simp only [gram, height, X, Z, reflect, rot]
  refine ⟨by ring, by ring, by ring⟩

theorem reflect_rot_scaled (i : Wall) (P : W) (hp : unit P) :
    mulW (height (reflect i P)) (reflect i (rot P)) =
      plus (mulW (-1) (rot (reflect i P)))
        (mulW (height (reflect i (rot P))) (reflect i P)) := by
  cases i with
  | frame1 =>
    rw [height_reflect_frame1, height_reflect_frame1, hp.1, height_rot, mulW_one,
      reflect_rot_frame1]
    simp only [mulW, plus, W.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  | frame3 =>
    rw [height_reflect_frame3, height_reflect_frame3, hp.1, height_rot, mulW_one,
      reflect_rot_frame3]
    simp only [mulW, plus, W.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  | curvature =>
    have hc := reflect_rot_curvature_coords P
    rw [hp.1, hp.2] at hc
    simp only [mulW, plus, W.mk.injEq]
    refine ⟨by linarith [hc.1], by linarith [hc.2.1], by linarith [hc.2.2]⟩

theorem reflect_rot (i : Wall) (P : W) (hp : unit P) (hd : height (reflect i P) ≠ 0) :
    reflect i (rot P) =
      plus (mulW (-1) (rot (refP i P)))
        (mulW (height (reflect i (rot P))) (refP i P)) := by
  have h := congrArg (mulW (height (reflect i P))⁻¹) (reflect_rot_scaled i P hp)
  have hinv : (height (reflect i P))⁻¹ * height (reflect i P) = 1 := by
    field_simp
  rw [mulW_mulW, hinv, mulW_one, mulW_plus] at h
  have h1 :
      mulW (height (reflect i P))⁻¹ (mulW (-1) (rot (reflect i P))) =
      mulW (-1) (rot (refP i P)) := by
    unfold refP unitDir
    rw [rot_mulW, mulW_mulW, mulW_mulW]
    rw [show (height (reflect i P))⁻¹ * -1 = -1 * (height (reflect i P))⁻¹ by ring]
  have h2 :
      mulW (height (reflect i P))⁻¹ (mulW (height (reflect i (rot P))) (reflect i P)) =
      mulW (height (reflect i (rot P))) (refP i P) := by
    unfold refP unitDir
    rw [mulW_mulW, mulW_mulW]
    rw [show (height (reflect i P))⁻¹ * height (reflect i (rot P)) =
      height (reflect i (rot P)) * (height (reflect i P))⁻¹ by ring]
  rw [h1, h2] at h
  exact h

theorem diffRef_rot (i : Wall) (P : W) (α : ℝ)
    (hp : unit P) (hd : height (reflect i P) ≠ 0) :
    diffRef i P (mulW α (rot P)) = mulW (refA i P α) (rot (refP i P)) := by
  have hrot := reflect_rot i P hp hd
  have hh : height (reflect i (mulW α (rot P))) = α * height (reflect i (rot P)) := by
    rw [reflect_mulW, height_mulW]
  have h1 :
      reflect i (mulW α (rot P)) =
        plus (mulW (α * -1) (rot (refP i P)))
          (mulW (α * height (reflect i (rot P))) (refP i P)) :=
    calc reflect i (mulW α (rot P))
        = mulW α (reflect i (rot P)) := reflect_mulW i α (rot P)
      _ = mulW α (plus (mulW (-1) (rot (refP i P)))
            (mulW (height (reflect i (rot P))) (refP i P))) := congrArg (mulW α) hrot
      _ = plus (mulW α (mulW (-1) (rot (refP i P))))
            (mulW α (mulW (height (reflect i (rot P))) (refP i P))) := mulW_plus _ _ _
      _ = plus (mulW (α * -1) (rot (refP i P)))
            (mulW (α * height (reflect i (rot P))) (refP i P)) := by
          rw [mulW_mulW, mulW_mulW]
  unfold diffRef refA
  rw [hh, h1, minus_plus_cancel_right, mulW_mulW]
  rw [show (height (reflect i P))⁻¹ * (α * -1) = -α / height (reflect i P) by ring]

theorem gram_reflect_refP (i : Wall) (Y P : W) :
    gram (reflect i Y) (refP i P) = gram Y P / height (reflect i P) := by
  unfold refP unitDir
  rw [gram_mulW_right, (mirrors i Y P).1]
  ring

theorem J_reflect (i : Wall) (Y P : W) :
    J (reflect i Y) (refP i P) = J Y P / height (reflect i P) :=
  gram_reflect_refP i Y P

theorem back_reflect (i : Wall) (P Y : W)
    (hj : J Y P ≠ 0) (hd : height (reflect i P) ≠ 0) :
    back (reflect i Y) (refP i P) = height (reflect i P) * back Y P := by
  unfold back
  rw [(mirrors i Y Y).1, J_reflect]
  field_simp

theorem eta_reflect (i : Wall) (P Y U : W)
    (hj : J Y P ≠ 0) (hd : height (reflect i P) ≠ 0) :
    eta (reflect i Y) (refP i P) (reflect i U) = eta Y P U := by
  unfold eta
  rw [gram_reflect_refP, J_reflect]
  field_simp

theorem gram_reflect_rot_refP (i : Wall) (P V : W)
    (hp : unit P) (hd : height (reflect i P) ≠ 0) :
    gram (reflect i V) (rot (refP i P)) =
      height (reflect i (rot P)) * gram (reflect i V) (refP i P) - gram V (rot P) := by
  have h := (mirrors i V (rot P)).1
  rw [reflect_rot i P hp hd, gram_plus_right, gram_mulW_right, gram_mulW_right] at h
  linarith

theorem transv_reflect (i : Wall) (P Y U : W)
    (hp : unit P) (hj : J Y P ≠ 0) (hd : height (reflect i P) ≠ 0) :
    transv (reflect i Y) (refP i P) (reflect i U) = -transv Y P U := by
  unfold transv
  rw [eta_reflect i P Y U hj hd, gram_reflect_rot_refP i P Y hp hd,
    gram_reflect_rot_refP i P U hp hd, gram_reflect_refP, gram_reflect_refP]
  unfold eta
  rw [show gram Y P = J Y P from rfl]
  field_simp; ring

theorem beta_reflect (i : Wall) (P Y U : W) (α : ℝ)
    (hp : unit P) (hj : J Y P ≠ 0) (hd : height (reflect i P) ≠ 0) :
    beta (reflect i Y) (refP i P) (reflect i U) (refA i P α) =
      -height (reflect i P) * beta Y P U α := by
  unfold beta refA
  rw [transv_reflect i P Y U hp hj hd, back_reflect i P Y hj hd, J_reflect]
  field_simp; ring

theorem unit_wave (p : ℝ) : unit (wave p) := by
  have h := ray_components (-2 * Real.sin p) (Real.sqrt 3 * Real.cos p + Real.sin p)
  unfold unit wave
  refine ⟨h.1, ?_⟩
  rw [h.2.2.2]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsc : Real.sin p ^ 2 + Real.cos p ^ 2 = 1 := Real.sin_sq_add_cos_sq p
  linear_combination -Real.cos p ^ 2 / 3 * hs - hsc

theorem J_section (P Q : W) (lam h : ℝ) (hp : unit P) :
    J (joint (mulW lam Q) P (h - lam)) P = lam * gram Q P := by
  unfold J
  rw [gram_joint_left, gram_mulW_left, hp.2]
  ring

theorem back_section (P Q : W) (lam h : ℝ)
    (hp : unit P) (hq : unit Q) (hlam : lam ≠ 0) (hQP : gram Q P ≠ 0) :
    back (joint (mulW lam Q) P (h - lam)) P = h - lam := by
  unfold back
  rw [gram_joint_self, gram_mulW_left, gram_mulW_right, gram_mulW_left,
    hq.2, hp.2, J_section P Q lam h hp]
  field_simp; ring

theorem eta_section (P Q : W) (lam h μ γ α : ℝ)
    (hp : unit P) (hlam : lam ≠ 0) (hQP : gram Q P ≠ 0) :
    eta (joint (mulW lam Q) P (h - lam)) P
        (plus (plus (mulW μ (minus Q P)) (mulW (lam * γ) (rot Q)))
          (mulW ((h - lam) * α) (rot P))) =
      μ / lam + γ * gram (rot Q) P / gram Q P := by
  unfold eta
  rw [J_section P Q lam h hp, gram_plus_left, gram_plus_left,
    gram_mulW_left, gram_mulW_left, gram_mulW_left,
    gram_minus_left, hp.2, gram_rot_self_orth]
  field_simp; ring

theorem transv_section (P Q : W) (lam h μ γ α : ℝ)
    (hp : unit P) (hq : unit Q) (hlam : lam ≠ 0) (hQP : gram Q P ≠ 0) :
    transv (joint (mulW lam Q) P (h - lam)) P
        (plus (plus (mulW μ (minus Q P)) (mulW (lam * γ) (rot Q)))
          (mulW ((h - lam) * α) (rot P))) =
      -lam * γ + (h - lam) * α := by
  unfold transv
  rw [eta_section P Q lam h μ γ α hp hlam hQP,
    gram_joint_left, gram_mulW_left, gram_self_rot_orth, mul_zero, add_zero,
    gram_plus_left, gram_plus_left,
    gram_mulW_left, gram_mulW_left, gram_mulW_left,
    gram_minus_left, gram_self_rot_orth, sub_zero, gram_rot_unit P hp]
  calc ((μ / lam + γ * gram (rot Q) P / gram Q P) * (lam * gram Q (rot P)) -
        (μ * gram Q (rot P) + lam * γ * gram (rot Q) (rot P) +
          (h - lam) * α * -3)) / 3
      = lam * γ * (gram (rot Q) P * gram Q (rot P) -
          gram Q P * gram (rot Q) (rot P)) / (3 * gram Q P) + (h - lam) * α := by
        field_simp; ring
    _ = lam * γ * (-3 * gram Q P) / (3 * gram Q P) + (h - lam) * α := by
        rw [gram_rot_unit_det P Q hp hq]
    _ = -lam * γ + (h - lam) * α := by
        field_simp

theorem beta_section (P Q : W) (lam h μ γ α : ℝ)
    (hp : unit P) (hq : unit Q) (hlam : lam ≠ 0) (hQP : gram Q P ≠ 0) :
    beta (joint (mulW lam Q) P (h - lam)) P
        (plus (plus (mulW μ (minus Q P)) (mulW (lam * γ) (rot Q)))
          (mulW ((h - lam) * α) (rot P))) α =
      -γ / gram Q P := by
  unfold beta
  rw [transv_section P Q lam h μ γ α hp hq hlam hQP,
    back_section P Q lam h hp hq hlam hQP, J_section P Q lam h hp]
  field_simp; ring

theorem J_line (p q lam h : ℝ) :
    J (line p q lam h) (wave p) = lam * gram (wave q) (wave p) :=
  J_section (wave p) (wave q) lam h (unit_wave p)

theorem back_line (p q lam h : ℝ)
    (hlam : lam ≠ 0) (hQP : gram (wave q) (wave p) ≠ 0) :
    back (line p q lam h) (wave p) = h - lam :=
  back_section (wave p) (wave q) lam h (unit_wave p) (unit_wave q) hlam hQP

theorem eta_line (p q lam h μ γ α : ℝ)
    (hlam : lam ≠ 0) (hQP : gram (wave q) (wave p) ≠ 0) :
    eta (line p q lam h) (wave p)
        (plus (plus (mulW μ (minus (wave q) (wave p))) (mulW (lam * γ) (rot (wave q))))
          (mulW ((h - lam) * α) (rot (wave p)))) =
      μ / lam + γ * gram (rot (wave q)) (wave p) / gram (wave q) (wave p) :=
  eta_section (wave p) (wave q) lam h μ γ α (unit_wave p) hlam hQP

theorem beta_line (p q lam h μ γ α : ℝ)
    (hlam : lam ≠ 0) (hQP : gram (wave q) (wave p) ≠ 0) :
    beta (line p q lam h) (wave p)
        (plus (plus (mulW μ (minus (wave q) (wave p))) (mulW (lam * γ) (rot (wave q))))
          (mulW ((h - lam) * α) (rot (wave p)))) α =
      -γ / gram (wave q) (wave p) :=
  beta_section (wave p) (wave q) lam h μ γ α (unit_wave p) (unit_wave q) hlam hQP

end Bianchi32.Co

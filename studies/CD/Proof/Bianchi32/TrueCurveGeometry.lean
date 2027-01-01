module
public import Bianchi32.TrueCurveField

@[expose] public section
noncomputable section
namespace Bianchi32.TrueCurve
open BianchiZero BianchiAttractor Set Filter Free Chamber
open BianchiPast (Path Sector)
open scoped Topology

/-! The limiting secant, its two endpoints and the outgoing branch. -/

def outgoing (P : W) := unitDir (reflect .curvature P)
def loss (P : W) (q : State) : ℝ :=
  passive q + |slope (q 0) (q 1) - slope (X P) (Z P)|

variable {P : W} {q : State}

theorem ray_form (hP : Regular P) : P = ray (X P) (Z P) := by
  have hh := hP.1
  rcases P with ⟨m,u,v⟩
  simp only [height,X,Z,ray,W.mk.injEq] at hh ⊢
  refine ⟨by ring,by ring,by linarith⟩

theorem unit_circle (hP : Regular P) : X P^2 + X P * Z P + Z P^2 = 3 := by
  have h := hP.2.1
  rw [gram,hP.1] at h
  linarith

theorem x_lower (hP : Regular P) : -2 ≤ X P := by
  nlinarith only [unit_circle hP, sq_nonneg (X P + 2 * Z P)]

theorem incident (hP : Regular P) (hi : coord .curvature P < 0) : X P < -1 := by
  rw [ray_form hP,coord,ray] at hi
  linarith

theorem exit_chart (hP : Regular P) :
    let d := 1 + 2*(1+X P)/3
    0 < d ∧ X (outgoing P) = -4 + (X P+4)/d ∧
      Z (outgoing P) = 2 + (Z P-2)/d := by
  intro d
  have hd : 0 < d := by unfold d; linarith [x_lower hP]
  have hX (a : W) : X (unitDir a) = X a / height a := by
    unfold X unitDir Transport.mulW
    ring
  have hZ (a : W) : Z (unitDir a) = Z a / height a := by
    unfold Z unitDir Transport.mulW
    ring
  obtain ⟨he,hx,hz⟩ := chord_exit (X P) (Z P) (x_lower hP)
  have he' : reflect .curvature P = reflect .curvature (ray (X P) (Z P)) :=
    congrArg (reflect .curvature) (ray_form hP)
  rw [outgoing,hX,hZ,he',he]
  exact ⟨hd,hx,hz⟩

theorem exiting (hP : Regular P) (hi : coord .curvature P < 0) :
    -1 < X (outgoing P) := by
  obtain ⟨hd,hx,_⟩ := exit_chart hP
  rw [hx,← sub_lt_iff_lt_add',lt_div_iff₀ hd]
  linarith [incident hP hi]

theorem identify (hP : Regular P) (hs : q ∈ space) (hx : X P < q 0)
    (he : loss P q + q 4 ^ 2 = 0) :
    q 0 = X (outgoing P) ∧ q 1 = Z (outgoing P) := by
  have hm := passive_nonneg q
  have hv := abs_nonneg (slope (q 0) (q 1) - slope (X P) (Z P))
  unfold loss at he
  have ha : slope (q 0) (q 1) = slope (X P) (Z P) := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    linarith only [hm,hv,he,sq_nonneg (q 4)]
  have hg : q 0 ^ 2 + q 0 * q 1 + q 1 ^ 2 = 3 := by
    have hg := hs.1
    unfold gauss at hg
    unfold passive Bsq at hm he
    linarith only [hg,hm,hv,he,sq_nonneg (q 4)]
  let ξ := (q 0+4)/(X P+4)
  have hp : 0 < X P+4 := by linarith [x_lower hP]
  have hq : 0 < q 0+4 := by linarith
  have hx' : -4 + ξ*(X P+4) = q 0 := by
    rw [show ξ * (X P+4) = q 0+4 from div_mul_cancel₀ _ hp.ne']
    ring
  have hz' : 2 + ξ*(Z P-2) = q 1 := by
    rw [slope,slope,div_eq_div_iff hq.ne' hp.ne'] at ha
    unfold ξ
    field_simp
    linear_combination -ha
  have hc := chord (X P) (Z P) ξ (unit_circle hP)
  dsimp only at hc
  rw [hx',hz',hg,show (1:ℝ)-3/3 = 0 by norm_num] at hc
  have hξ : 1 < ξ := (lt_div_iff₀ hp).mpr (by linarith)
  obtain ⟨hd,hx₁,hz₁⟩ := exit_chart hP
  have hr := (mul_eq_zero.mp hc.symm).resolve_left (mul_pos (by norm_num) (sub_pos.mpr hξ)).ne'
  have hv' : ξ = 1/(1+2*(1+X P)/3) := by
    rw [eq_div_iff hd.ne']
    linarith only [hr]
  rw [hv'] at hx' hz'
  rw [hx₁,hz₁,←hx',←hz']
  constructor <;> ring

/-- On any closed half of the chord separated from the incident endpoint,
small total mass and secant error select the reflected direction uniformly. -/
theorem near_exit (hP : Regular P) {a : ℝ} (ha : X P < a)
    {A : Set State} (hA : IsOpen A)
    (hmem : ∀ q : State, q 0 = X (outgoing P) → q 1 = Z (outgoing P) → q ∈ A) :
    ∃ η : ℝ, 0 < η ∧ ∀ q ∈ space, a ≤ q 0 → loss P q + q 4 ^ 2 < η → q ∈ A := by
  let S := (space ∩ {q : State | a ≤ q 0}) ∩ Aᶜ
  have hS : IsCompact S := (space_compact.inter_right
    (isClosed_le continuous_const (continuous_apply 0))).inter_right hA.isClosed_compl
  have hs : ContinuousOn (fun q : State => slope (q 0) (q 1)) S := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro q hq
    have := (abs_le.mp (BianchiPast.coord _ hq.1.1 0)).1
    linarith
  have hc : ContinuousOn (fun q : State => loss P q + q 4 ^ 2) S := by
    unfold loss passive Bsq
    fun_prop
  obtain ⟨η,hη,hb⟩ := hS.exists_forall_le' hc (a := 0) (by
    intro q hq
    have hz : 0 ≤ loss P q + q 4 ^ 2 :=
      add_nonneg (add_nonneg (passive_nonneg q) (abs_nonneg _)) (sq_nonneg _)
    refine hz.lt_of_ne (fun he => ?_)
    obtain ⟨hx,hz'⟩ := identify hP hq.1.1 (ha.trans_le hq.1.2) he.symm
    exact hq.2 (hmem q hx hz'))
  refine ⟨η,hη,?_⟩
  intro q hq hqa h
  by_contra hn
  exact h.not_ge (hb q ⟨⟨hq,hqa⟩,hn⟩)

end Bianchi32.TrueCurve

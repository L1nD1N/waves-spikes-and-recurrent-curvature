module
public import Bianchi32.ScatterSectionBase

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport Co
open scoped Topology Real

/-! Exact differentiation along a ray section at fixed height. -/

structure SectionJet (e : Jet) (T p q l h dp dq dl : ℝ) : Prop where
  logs : e.Y = mulW T (Transport.line p q l h)
  dir : e.P = wave p
  tangent : e.U = mulW T (Central.sectionU p q l h dl (dq/√3) (dp/√3))
  angle : e.a = dp/√3
  horizontal : height e.U = 0
  support : e.j = T*(l*gram (wave q) (wave p))
  positive : 0 < e.j
  lam_pos : 0 < l
  inner : 0 < gram (wave q) (wave p)
  u : e.u = dl/l + (dq/√3)*gram (rot (wave q)) (wave p)/gram (wave q) (wave p)
  v : e.v = -(dq/√3)/gram (wave q) (wave p)

variable {f : ℝ → Data} {x T h dp dq dl : ℝ} {p q l : ℝ → ℝ}

theorem section_hasDeriv (hf : Smooth f x) (hT : 0 < T)
    (hp : HasDerivAt p dp x) (hq : HasDerivAt q dq x) (hl : HasDerivAt l dl x)
    (hr : ∀ᶠ y in 𝓝 x, RayAt (f y) T (p y) (q y) (l y) h)
    (hu : Free.Above 11 (jet f x).Y) :
    SectionJet (jet f x) T (p x) (q x) (l x) h dp dq dl := by
  have he : ∀ᶠ y in 𝓝 x, Free.unitVel (orbit (f y).val 0) = wave (p y) := by
    filter_upwards [hr,Free.near_above hf hu] with y hy hy'
    exact Free.unitVel_wave (by norm_num : (10:ℝ) ≤ 11-1) hy' hy
  have hY : (jet f x).Y = _ := hr.self_of_nhds.1
  have hP : (jet f x).P = _ := he.self_of_nhds
  have hU := Central.jet_deriv hp hq hl (f := f) (T := T) (h := h) (hr.mono fun _ hy => hy.1)
  have ha : (jet f x).a = dp/√3 := Central.unit_deriv hp he
  have hj : (jet f x).j = T*(l x*gram (wave (q x)) (wave (p x))) := by
    rw [Jet.j,hY,hP,section_J_scale,J_line]
  have hw : unit (jet f x).P := hP.symm ▸ unit_wave _
  have hpos : 0 < (jet f x).j := lt_of_lt_of_le (by norm_num) (support_lower hw (by norm_num) hu)
  have hm : 0 < l x*gram (wave (q x)) (wave (p x)) :=
    pos_of_mul_pos_right (hpos.trans_eq hj) hT.le
  have hlam := pos_of_mul_pos_left hm (section_inner (unit_wave _) (unit_wave _)).1
  have hg := pos_of_mul_pos_right hm hlam.le
  refine ⟨hY,hP,hU,ha,?_,hj,hpos,hlam,hg,?_,?_⟩
  · rw [hU,height_mulW,section_horizontal,mul_zero]
  · rw [Jet.u,hY,hP,hU,section_eta_scale hT.ne',Central.sectionU]
    exact eta_line _ _ _ _ _ _ _ hlam.ne' hg.ne'
  · rw [Jet.v,hY,hP,hU,ha,section_beta_scale hT.ne',Central.sectionU]
    exact beta_line _ _ _ _ _ _ _ hlam.ne' hg.ne'

theorem section_jet (hf : Smooth f x) (hT : 0 < T)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) (hl : DifferentiableAt ℝ l x)
    (hr : ∀ᶠ y in 𝓝 x, RayAt (f y) T (p y) (q y) (l y) h)
    (hu : Free.Above 11 (jet f x).Y) :
    SectionJet (jet f x) T (p x) (q x) (l x) h (deriv p x) (deriv q x) (deriv l x) :=
  section_hasDeriv hf hT hp.hasDerivAt hq.hasDerivAt hl.hasDerivAt hr hu

end Bianchi32.Quant

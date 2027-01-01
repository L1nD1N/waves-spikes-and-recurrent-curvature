module
public import Bianchi32.FreeMargins

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight
open scoped Topology

/-! A central free flight determines a family of windows.
The admissible displacement of the initial physical position grows
linearly in H. Each perturbed line uses its own affine arrival time. -/

variable {p : Scale} {e d : Data} {s t c M : ℝ} {a : Face}

structure EndFace (p : Scale) (d : Data) (a : Face) (c s : ℝ) : Prop where
  length : p.A ≤ 48*s
  upper : s ≤ p.H
  clear : Within d p.L s
  hit : a.level d s = c
  fast : 2 ≤ p.B*a.slope d
  sep : ∀ i, a ≠ .incoming i → p.A ≤ coord i (walls (orbit d.val s))

theorem Face.horizontal_slope (d : Data) : Face.horizontal.slope d = 1 :=
  (ray_components _ _).1

theorem Face.slope_bound (a : Face) (d : Data) : |a.slope d| ≤ 6 := by
  cases a with
  | incoming i =>
    simp only [slope,normal,abs_neg]
    exact vel_bound (sector d 0) i
  | horizontal => rw [horizontal_slope]; norm_num

theorem Face.ideal_distance (hp : 0 < p.B) (hv : 1 ≤ p.B*a.slope e) :
    |a.ideal e c - s| ≤ p.B * |c - a.normal (prediction e s)| := by
  have hh := pos_of_mul_pos_right (zero_lt_one.trans_le hv) hp.le
  have he : c-a.normal (prediction e s) = (a.ideal e c-s)*a.slope e := by
    rw [normal_predict,ideal,sub_mul,div_mul_cancel₀ _ hh.ne']
    ring
  rw [he,abs_mul,abs_of_pos hh]
  linarith only [mul_le_mul_of_nonneg_right hv (abs_nonneg (a.ideal e c-s))]

namespace EndFace

variable (h : EndFace p d a c s)
include h

theorem mem : s ∈ Icc 0 p.H := ⟨by linarith [p.margin_pos,h.length],h.upper⟩

theorem near : Near p d d := Near.refl (h.clear _ ⟨le_rfl,h.mem.1⟩)

theorem slope (he : Near p e d) : 1 ≤ p.B*a.slope e := by
  have hh := (abs_le.mp (he.slope a)).1
  linarith only [h.fast,p.radius_dir,mul_le_mul_of_nonneg_left hh p.inv_pos.le]

theorem center : |a.ideal d c - s| ≤ 1/4 := by
  have hh := Face.ideal_distance (a := a) (c := c) (s := s) p.inv_pos (h.slope h.near)
  have he : |c - a.normal (prediction d s)| ≤ 2*p.err := by
    rw [←h.hit]
    exact a.normal_bound (wall_close h.mem h.clear)
  linarith only [hh,p.err_bound,mul_le_mul_of_nonneg_left he p.inv_pos.le]

theorem close (he : Near p e d) : |a.ideal e c - s| ≤ p.A/1000 := by
  have hh := Face.ideal_distance (a := a) (c := c) (s := s) p.inv_pos (h.slope he)
  have ha := he.offset h.mem h.clear a
  rw [h.hit] at ha
  linarith only [hh,p.err_bound,p.radius_time,p.size,mul_le_mul_of_nonneg_left ha p.inv_pos.le]

theorem ideal_pos (he : Near p e d) : 0 < a.ideal e c := by
  linarith only [(abs_le.mp (h.close he)).1,h.length,p.margin_pos]

theorem moved (he : Near p e d) (hm : M ∈ Icc (a.ideal e c + 1/2) (a.ideal e c + 5/4))
    (i : Wall) : |coord i (prediction e M) - coord i (walls (orbit d.val s))| ≤ p.A/100 := by
  have hh := abs_le.mp (h.close he)
  have hd : |M-s| ≤ p.A/1000+5/4 := by rw [abs_le]; constructor <;> linarith [hm.1,hm.2]
  have hv : |coord i (prediction e M)-coord i (prediction e s)| ≤ (p.A/1000+5/4)*6 := by
    rw [predict,predict,add_sub_add_left_eq_sub,←sub_mul,abs_mul]
    exact mul_le_mul hd (vel_bound (sector e 0) i) (abs_nonneg _) ((abs_nonneg _).trans hd)
  have hw := wall_close h.mem h.clear i
  have hx := he.pred h.mem i
  rw [abs_sub_comm] at hw
  refine (abs_sub_le _ (coord i (prediction e s)) _).trans ?_
  have hy := (abs_sub_le _ _ _).trans (add_le_add hx hw)
  linarith only [hv,hy,p.radius_pos_bound,p.size,p.err_small]

theorem target (he : Near p e d) (hm : M ∈ Icc (a.ideal e c + 1/2) (a.ideal e c + 5/4)) :
    c + 2*p.err < a.normal (prediction e M) ∧ a.normal (prediction e M) ≤ c+8 := by
  have hs := h.slope he
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hs) p.inv_pos.le
  have h1 : a.level e 0 + a.ideal e c*a.slope e = c := by
    rw [Face.ideal,div_mul_cancel₀ _ hp.ne']; ring
  have hlo : 4*p.err < a.slope e := by
    apply lt_of_mul_lt_mul_left _ p.inv_pos.le
    linarith only [p.err_bound,hs]
  rw [Face.normal_predict]
  constructor
  · linarith only [hlo,h1,mul_le_mul_of_nonneg_right hm.1 hp.le]
  · linarith only [h1,(abs_le.mp (a.slope_bound e)).2,mul_le_mul_of_nonneg_right hm.2 hp.le]

theorem stop (he : Near p e d) (hm : M ∈ Icc (a.ideal e c + 1/2) (a.ideal e c + 5/4)) :
    Above (p.L/2+1) (prediction e M) := by
  intro i
  by_cases hi : a = .incoming i
  · subst a
    have hu := (h.target he hm).2
    have hl := h.clear s ⟨h.mem.1,le_rfl⟩ i
    have ht := h.hit
    simp only [Face.level,Face.normal] at ht hu
    linarith only [ht,hu,hl,p.cut]
  · have hh := (abs_le.mp (h.moved he hm i)).1
    linarith only [hh,h.sep i hi,p.margin,p.duration,p.cut]

theorem windows (he : Near p e d) (hm : M ∈ Icc (a.ideal e c + 1/2) (a.ideal e c + 5/4)) :
    Window e a c (p.L/2) M p.B := by
  have hm0 : 0 ≤ M := by linarith [h.ideal_pos he,hm.1]
  have hm1 : M ≤ 2*p.H+2 := by
    linarith only [hm.2,(abs_le.mp (h.close he)).2,p.horizon,h.upper,p.H_pos]
  have hr := p.err_le hm0 hm1
  have hv := h.slope he
  refine ⟨by linarith [p.cut],hm0,by linarith [p.inverse],?_,hv,?_,h.stop he hm,?_,?_⟩
  · linarith only [p.err_bound,mul_le_mul_of_nonneg_left hr p.inv_pos.le]
  · intro i
    linarith only [he.clear i,p.cut]
  · have hi := h.ideal_pos he
    have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hv) p.inv_pos.le
    exact sub_pos.mp (by simpa only [Face.ideal,div_mul_cancel₀ _ hp.ne'] using mul_pos hi hp)
  · linarith only [hr,(h.target he hm).1]

theorem gap : Gap p d a c s := by
  have hc := abs_le.mp h.center
  have hw : Window d a c (p.L/2) (s+1) p.B :=
    h.windows h.near ⟨by linarith,by linarith⟩
  refine ⟨h.length,h.upper,h.clear,h.hit,hw,
    (hw.unique ⟨h.mem.1,by linarith⟩ h.hit).symm,?_⟩
  intro e he
  exact ⟨h.close he,fun M hm => h.windows he ⟨hm.1,by linarith [hm.2]⟩⟩

end EndFace
end Bianchi32.Free

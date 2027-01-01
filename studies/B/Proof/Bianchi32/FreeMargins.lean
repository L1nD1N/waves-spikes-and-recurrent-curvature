module
public import Bianchi32.FreeChainBase

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight
open scoped Topology

/-! Common quantitative margins for an entire block of flights. -/

variable {p : Scale} {e d : Data} {s t : ℝ} {a : Face}

namespace Scale

variable (p : Scale)

def err := rapid (p.L/2) (2*p.H+2)

theorem err_pos : 0 < p.err := rapid_pos _ (by linarith [p.H_pos])

theorem err_bound : p.B*p.err ≤ 1/100 := by
  unfold err
  linarith only [p.small]

theorem err_small : p.err ≤ 1/100 := by
  linarith only [p.err_bound,p.err_pos,mul_le_mul_of_nonneg_right p.inverse p.err_pos.le]

theorem err_le (hs : 0 ≤ s) (ht : s ≤ 2*p.H+2) :
    rapid (p.L/2) s ≤ p.err := rapid_mono _ hs ht

theorem err_le' (hs : 0 ≤ s) (ht : s ≤ p.H) :
    rapid (p.L/2) s ≤ p.err := p.err_le hs (by linarith)

theorem radius_eq : (10^6*p.B^2*(p.H+2))*p.radius = p.A := by
  have := p.H_pos
  have := p.inv_pos
  exact mul_div_cancel₀ _ (by positivity)

theorem radius_le : p.B*(p.H+2)*p.radius ≤ p.A/10^6 := by
  have hp := p.inv_pos
  have hh := p.H_pos
  have hr := p.radius_pos
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ p.B by linarith [p.inverse])
    (by positivity : 0 ≤ p.B*(p.H+2)*p.radius)
  linarith only [h,p.radius_eq]

theorem radius_dir : p.B*p.radius ≤ 1/1000 := by
  apply le_of_mul_le_mul_right _ (show 0 < p.H+2 by linarith [p.H_pos])
  linarith only [p.radius_le,p.horizon,p.H_pos]

theorem radius_time : p.B*p.H*p.radius ≤ p.A/10^6 := by
  linarith only [p.radius_le,mul_pos p.inv_pos p.radius_pos]

theorem radius_pos_bound : p.H*p.radius ≤ p.A/10^6 := by
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ p.B by linarith [p.inverse])
    (mul_pos p.H_pos p.radius_pos).le
  linarith only [p.radius_time,h]

theorem size : 20000 ≤ p.A := by linarith [p.margin,p.cut,p.duration]

end Scale

theorem Within.half (h : Within d p.L t) : Within d (p.L/2) t := by
  intro u hu i
  exact (half_le_self p.cut_pos.le).trans (h u hu i)

theorem wall_close (ht : t ∈ Icc 0 p.H) (hf : Within d p.L t) (i : Wall) :
    |coord i (walls (orbit d.val t)) - coord i (prediction d t)| ≤ p.err :=
  (wall_error ht.1 hf.half i).trans ((error_le _ ht.1).trans (p.err_le' ht.1 ht.2))

theorem dir_close (ht : t ∈ Icc 0 p.H) (hf : Within d p.L t) (i : Wall) :
    |coord i (vel (orbit d.val t)) - coord i (vel (orbit d.val 0))| ≤ p.err := by
  refine (vel_error ht.1 hf.half i).trans ?_
  have h := speed_le (p.L/2) ht.1
  linarith only [h,p.err_le' ht.1 ht.2,tiny_pos (p.L/2)]

theorem rate_close (ht : t ∈ Icc 0 p.H) (hf : Within d p.L t) (i : Wall) :
    |coord i (vel (orbit d.val t)) + coord i (drift (orbit d.val t)) -
      coord i (vel (orbit d.val 0))| ≤ p.err :=
  (speed_error ht.1 hf.half i).trans ((speed_le _ ht.1).trans (p.err_le' ht.1 ht.2))

theorem Near.refl (h : Above p.L (walls (orbit d.val 0))) : Near p d d :=
  ⟨h,by intro i; simpa using (mul_pos p.H_pos p.radius_pos).le,
    by intro i; simpa using p.radius_pos.le⟩

theorem Near.pred (h : Near p e d) (hs : s ∈ Icc 0 p.H) (i : Wall) :
    |coord i (prediction e s) - coord i (prediction d s)| ≤ 2*p.H*p.radius := by
  rw [predict,predict,add_sub_add_comm,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hs.1]
  linarith only [h.pos i,mul_le_mul hs.2 (h.dir i) (abs_nonneg _) p.H_pos.le]

theorem Near.slope (h : Near p e d) (a : Face) :
    |a.slope e - a.slope d| ≤ 2*p.radius := a.normal_bound h.dir

theorem Near.offset (h : Near p e d) (hs : s ∈ Icc 0 p.H)
    (hf : Within d p.L s) (a : Face) :
    |a.level d s - a.normal (prediction e s)| ≤ 2*p.err + 4*p.H*p.radius := by
  have hd : |a.level d s - a.normal (prediction d s)| ≤ 2*p.err :=
    a.normal_bound (wall_close hs hf)
  have he := a.normal_bound (h.pred hs)
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans (add_le_add hd (he.trans_eq (by ring)))

end Bianchi32.Free

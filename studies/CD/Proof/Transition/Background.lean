module
public import Transition.BackgroundTaub

@[expose] public section
noncomputable section
namespace Transition.Background
open Real Set Metric
open scoped NNReal

open Tilt

/-! Componentwise forms of background comparison. The assumptions allow
a continuous trajectory on the closed interval which is known to obey
the normalized equations only in the open region |e| < 1. No constraint
or sign assumption on N is used. -/

structure SolvesOn (U : ℝ → Vec ℝ) (e N : ℝ → ℝ) (L : ℝ) : Prop where
  contU : ContinuousOn U (Icc (-L) L)
  conte : ContinuousOn e (Icc (-L) L)
  contN : ContinuousOn N (Icc (-L) L)
  dU : ∀ t ∈ Ico (-L) L, |e t| < 1 →
    HasDerivWithinAt U (unmix (e t) (F (U t) (N t))) (Ici t) t
  de : ∀ t ∈ Ico (-L) L, |e t| < 1 →
    HasDerivWithinAt e ((N t / 2 - 1) * e t) (Ici t) t
  dN : ∀ t ∈ Ico (-L) L, |e t| < 1 →
    HasDerivWithinAt N (2*N t*(1-dot (U t) (U t)/4+N t/4)) (Ici t) t

variable {U : ℝ → Vec ℝ} {e N c d : ℝ → ℝ} {m M ε L d₀ : ℝ}

theorem compare_scaled (hm : |m| ≤ M) (hL : 0 ≤ L)
    (hs : SolvesOn U e N L) (hd₀ : |d₀| ≤ 1) (hd : ContinuousOn d (Icc (-L) L))
    (dd : ∀ t ∈ Ico (-L) L, |e t| < 1 →
      HasDerivWithinAt d (N t/2*d t) (Ici t) t)
    (hU : ‖U (-L) - taub m (-L)‖ ≤ ε) (he : |e (-L)| ≤ ε) (hN : |N (-L)| ≤ ε)
    (hi : |d (-L) - d₀| ≤ ε) (hsmall : error M ε L < 1/2) (t : ℝ) (ht : t ∈ Icc (-L) L) :
    ‖U t - taub m t‖ ≤ error M ε L ∧ |e t| ≤ error M ε L ∧ |N t| ≤ error M ε L ∧
    |d t - d₀| ≤ error M ε L ∧ 3/4 ≤ 1 - e t ^ 2 := by
  let x : ℝ → Point := fun t => (U t, e t, N t, d t)
  have hc : ContinuousOn x (Icc (-L) L) :=
    hs.contU.prodMk (hs.conte.prodMk (hs.contN.prodMk hd))
  have dx (s : ℝ) (hu : s ∈ Ico (-L) L) (hr : |(x s).2.1| < 1) :
      HasDerivWithinAt x (field (x s)) (Ici s) s :=
    (hs.dU s hu hr).prodMk ((hs.de s hu hr).prodMk ((hs.dN s hu hr).prodMk (dd s hu hr)))

  have hx : dist (x (-L)) (model m d₀ (-L)) ≤ ε := by
    rw [model,dist_reference,max_le_iff,max_le_iff,max_le_iff]
    exact ⟨hU,he,hN,hi⟩
  obtain ⟨h,hreg,_⟩ := uniform_track hm hd₀ hL hc dx hx hsmall t ht
  rw [model,dist_reference,max_le_iff,max_le_iff,max_le_iff] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,hreg⟩

/-- Uniform tracking and quantitative avoidance of tilt degeneracy. -/
theorem compare (hm : |m| ≤ M) (hL : 0 ≤ L)
    (hs : SolvesOn U e N L)
    (hU : ‖U (-L) - taub m (-L)‖ ≤ ε) (he : |e (-L)| ≤ ε) (hN : |N (-L)| ≤ ε)
    (hsmall : ε * exp (rate M * L) < 1/2) (t : ℝ) (ht : t ∈ Icc (-L) L) :
    ‖U t - taub m t‖ ≤ error M ε L ∧ |e t| ≤ error M ε L ∧ |N t| ≤ error M ε L ∧
    3/4 ≤ 1 - e t ^ 2 := by
  have hd (s : ℝ) (_ : s ∈ Ico (-L) L) (_ : |e s| < 1) :
      HasDerivWithinAt (fun _ => (0:ℝ)) (N s/2*0) (Ici s) s := by
    rw [mul_zero]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  have hi : |(0:ℝ)-0| ≤ ε := by simpa using (abs_nonneg _).trans he
  obtain ⟨hu,he',hn,_,hr⟩ := compare_scaled hm hL hs (by norm_num : |(0:ℝ)| ≤ 1)
    continuousOn_const hd hU he hN hi hsmall t ht
  exact ⟨hu,he',hn,hr⟩

theorem scaled_speed_deriv {t : ℝ}
    (hc : HasDerivWithinAt c ((N t / 2 - 1) * c t) (Ici t) t) :
    HasDerivWithinAt (fun s => c s * exp s) (N t / 2 * (c t * exp t)) (Ici t) t := by
  convert! hc.mul (hasDerivAt_exp t).hasDerivWithinAt using 1
  ring

/-- The extra coordinate measures relative speed error against exp(−t).
Small initial relative error therefore stays small even if c itself is
large near the incoming end. -/
theorem compare_speed (hm : |m| ≤ M) (hL : 0 ≤ L)
    (hs : SolvesOn U e N L) (hc : ContinuousOn c (Icc (-L) L))
    (dc : ∀ t ∈ Ico (-L) L, |e t| < 1 →
      HasDerivWithinAt c ((N t / 2 - 1) * c t) (Ici t) t)
    (hU : ‖U (-L) - taub m (-L)‖ ≤ ε) (he : |e (-L)| ≤ ε) (hN : |N (-L)| ≤ ε)
    (hi : |c (-L)*exp (-L) - 1| ≤ ε) (hsmall : ε * exp (rate M * L) < 1/2)
    (t : ℝ) (ht : t ∈ Icc (-L) L) :
    ‖U t - taub m t‖ ≤ error M ε L ∧ |e t| ≤ error M ε L ∧ |N t| ≤ error M ε L ∧
    |c t * exp t - 1| ≤ error M ε L ∧ 3/4 ≤ 1 - e t ^ 2 :=
  compare_scaled hm hL hs (by norm_num : |(1:ℝ)| ≤ 1)
    (hc.mul continuous_exp.continuousOn) (fun u hu hr => scaled_speed_deriv (dc u hu hr))
    hU he hN hi hsmall t ht

/-- Conversion from the physical tilt e = h c and the original Base
equations. The parameter h is constant along the background. -/
theorem physical {h : ℝ} (hU : ContinuousOn U (Icc (-L) L))
    (hc : ContinuousOn c (Icc (-L) L)) (hN : ContinuousOn N (Icc (-L) L))
    (dU : ∀ t ∈ Ico (-L) L, |h*c t| < 1 →
      HasDerivWithinAt U (Base.B ⟨U t,c t,h,N t⟩) (Ici t) t)
    (dc : ∀ t ∈ Ico (-L) L, |h*c t| < 1 →
      HasDerivWithinAt c ((N t / 2 - 1) * c t) (Ici t) t)
    (dN : ∀ t ∈ Ico (-L) L, |h*c t| < 1 →
      HasDerivWithinAt N (2*N t*Base.M ⟨U t,c t,h,N t⟩) (Ici t) t) :
    SolvesOn U (fun s => h*c s) N L := by
  refine ⟨hU,continuousOn_const.mul hc,hN,dU,?_,dN⟩
  intro t ht hr
  convert! (dc t ht hr).const_mul h using 1
  ring

end Transition.Background

module
public import Transition.CenteredTube
public import Transition.Clock

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

/-! A centred homogeneous return in the original variable u.
The equations are required on the open interval where |e| < 1.
Neither this strict inequality nor any pointwise comparison on the
window is assumed. The first-exit estimate will supply both. -/

structure Evolution (L : ℝ) (A : ℝ → Base ℝ) : Prop where
  contU : ContinuousOn (fun s => (A s).U) (window L)
  conte : ContinuousOn (fun s => (A s).e) (window L)
  contN : ContinuousOn (fun s => (A s).N) (window L)
  contc : ContinuousOn (fun s => (A s).c) (window L)
  dU : ∀ s ∈ source L, |(A s).e| < 1 → HasDerivAt (fun u => (A u).U) (A s).B s
  de : ∀ s ∈ source L, |(A s).e| < 1 →
    HasDerivAt (fun u => (A u).e) ((A s).lam * (A s).e) s
  dN : ∀ s ∈ source L, |(A s).e| < 1 →
    HasDerivAt (fun u => (A u).N) (2 * (A s).N * (A s).M) s
  dc : ∀ s ∈ source L, |(A s).e| < 1 →
    HasDerivAt (fun u => (A u).c) ((A s).lam * (A s).c) s

def normalized (A : ℝ → Base ℝ) (s : ℝ) : Background.Point :=
  ((A s).U,(A s).e,(A s).N,(A s).c * exp s)

variable {M m L ε : ℝ} {A : ℝ → Base ℝ}

theorem Evolution.cont (h : Evolution L A) : ContinuousOn (normalized A) (window L) :=
  h.contU.prodMk (h.conte.prodMk (h.contN.prodMk (h.contc.mul continuous_exp.continuousOn)))

theorem Evolution.deriv (h : Evolution L A) {s : ℝ} (hs : s ∈ source L)
    (he : |(A s).e| < 1) :
    HasDerivAt (normalized A) (Background.field (normalized A s)) s := by
  have hd : HasDerivAt (fun u => (A u).c * exp u) ((A s).N/2 * ((A s).c * exp s)) s := by
    convert! (h.dc s hs he).mul (hasDerivAt_exp s) using 1
    unfold Base.lam
    ring
  exact (h.dU s hs he).prodMk ((h.de s hs he).prodMk ((h.dN s hs he).prodMk hd))

theorem taub_at_zero (m : ℝ) : Background.taub m 0 = ![0,0,0,m] := by
  simp [Background.taub,Wall.taubT,Wall.taubS]

/-- The order of the four physical shear components is X,Y,Z,W. -/
theorem center_bound (hm : |m| ≤ M) (h : Evolution L A)
    (hU : ‖(A 0).U - Background.taub m 0‖ ≤ ε) (he : |(A 0).e| ≤ ε)
    (hN : |(A 0).N| ≤ ε) (hc : |(A 0).c - 1| ≤ ε)
    (hsmall : ε * exp (Background.K M * (L+2)) < 1/2)
    (t : ℝ) (ht : t ∈ window L) :
    dist (normalized A t) (Background.model m 1 t) ≤ ε * exp (Background.K M * |t|) := by
  have hi : dist (normalized A 0) (Background.model m 1 0) ≤ ε := by
    rw [Background.model,Background.dist_reference,max_le_iff,max_le_iff,max_le_iff]
    exact ⟨hU,he,hN,by simpa [normalized] using hc⟩
  have dh := Background.model_deriv m 1
  refine Background.centered_tube (r := 1/2) (Background.K_spec M) h.cont ?_ ?_ ?_ ?_
    hi hsmall t ht
  · intro s hs hnear
    rw [Background.model,Background.dist_reference,max_lt_iff,max_lt_iff] at hnear
    exact h.deriv hs (hnear.2.1.trans (by norm_num))
  · exact (continuous_iff_continuousAt.mpr fun s => (dh s).continuousAt).continuousOn
  · exact fun s _ => dh s
  · exact fun s _ => Background.tube_subset ((Background.taub_norm m s).trans hm) (by norm_num)

end Transition.Clock

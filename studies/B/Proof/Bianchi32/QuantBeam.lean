module
public import Bianchi32.QuantRange
public import Bianchi32.QuantStep

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! A beam is a genuine curve of data before a flight. Its estimates
are pointwise because the initial ratio D can vary along the curve. -/

def widthCost (p : Plan) (Z : ℝ) := p.x^52*Z*p.T

structure Beam (p : Plan) (i n : ℕ) (D : ℝ) (f : ℝ → Data) (x : ℝ) : Prop where
  smooth : Smooth f x
  clear : ∀ᶠ z in 𝓝 x, Free.Above p.w (jet f z).Y
  size : limW (jet f x).Y (200*p.T)
  vec : limW (jet f x).U (p.x^50*p.T*|(jet f x).a|)
  guard : Guard p D (limitQ p i n) (limitE p i n) (jet f x)

variable {p : Plan} {i n : ℕ} {D Z x s c r : ℝ} {e m : Jet} {f : ℝ → Data} {τ : ℝ → ℝ}
  {a : Free.Face} {j : Wall} {d : Data}

theorem Funded.next (h : Funded p i) (hn : (n:ℝ)+1 ≤ p.x^8)
    (g : Guard p D (limitQ p i n) (limitE p i n) e)
    (hu : unit e.P) (hy : limW e.Y (200*p.T)) (h' : Move p e m) :
    Guard p D (limitQ p i (n+1)) (limitE p i (n+1)) m := by
  have hh := h.safe (n := n+1) (by rwa [Nat.cast_succ])
  rw [limitQ_succ] at hh
  rw [limitQ_succ,limitE_succ]
  exact g.step h' (g.small hu hy) hh

namespace Beam
variable (h : Beam p i n D f x)
include h

theorem input : Input p (jet f x) :=
  ⟨jet_unit p (p.half h.clear.self_of_nhds),h.size,h.vec,h.guard.floor,h.guard.speed⟩

theorem bound (hz : D ≤ Z) : |(jet f x).a| ≤ 2000*Z*p.T :=
  (h.guard.small h.input.unit h.size).trans (by
    linarith only [mul_le_mul_of_nonneg_right hz p.T0.le])

theorem positions (hz : D ≤ Z) : limW (jet f x).U (widthCost p Z * p.T) := by
  apply h.vec.mono
  have he : 2000*p.x^50 ≤ p.x^52 := mul_le p.x1 (by linarith only [p.large]) (by decide)
  have hz' := h.guard.dp.trans_le hz
  unfold widthCost
  linarith only [mul_le_mul_of_nonneg_right he
    (mul_nonneg hz'.le (sq_nonneg p.T)),
    mul_le_mul_of_nonneg_left (h.bound hz) (mul_nonneg (pow_nonneg p.x0.le 50) p.T0.le)]

theorem velocity (hz : D ≤ Z) (j : Wall) :
    |deriv (Free.velocity f 0 j) x| ≤ widthCost p Z := by
  apply le_trans (jet_velocity p h.smooth (p.half h.clear.self_of_nhds) h.guard.speed
    le_rfl h.vec j)
  have he : 200000 ≤ p.x^52 :=
    le_trans (by linarith only [p.large]) (single p.x1 (by decide))
  unfold widthCost
  linarith only [h.bound hz,mul_le_mul_of_nonneg_right he (mul_pos (h.guard.dp.trans_le hz) p.T0).le]

theorem arrival (g : Free.Gap p.scale d a c s) (h' : Glued p f τ d a c s x)
    (hb : Funded p i) (hn : (n:ℝ)+1 ≤ p.x^8) :
    Guard p D (limitQ p i (n+1)) (limitE p i (n+1)) (jet (shift f τ) x) :=
  hb.next hn h.guard h.input.unit h.size (h'.move g h.input)

theorem through (g : Free.Gap p.scale d (.incoming j) (-p.scale.L) s)
    (h' : Passage p f τ d j s x) (hb : Funded p i) (hn : (n:ℝ)+2 ≤ p.x^8)
    (hy : limW (walls (orbit d.val s)) (50*p.T)) :
    Beam p i (n+2) D (across p f τ) x := by
  have ht := h.arrival g h'.toGlued hb (by linarith only [hn])
  have hs := (h'.bound g hy).mono (by linarith only [p.T0] : 60*p.T ≤ 200*p.T)
  obtain ⟨hm,hv⟩ := h'.scatter ht hs
  exact ⟨h'.after,h'.exit,h'.bound_after g hy,hv,hb.next (n := n+1)
    (by rw [Nat.cast_succ]; linarith only [hn]) ht h'.unit hs hm⟩

end Beam

theorem beam_near {D : ℝ → ℝ} (h0 : f 0 = d)
    (h : ∀ y ∈ Icc (-r) r, Beam p i n (D y) f y)
    (hz : ∀ y ∈ Icc (-r) r, D y ≤ Z) (hr : widthCost p Z*r ≤ 1/p.x^22) :
    ∀ y ∈ Icc (-r) r, ∀ᶠ z in 𝓝 y, Free.Near p.scale (f z) d :=
  near_of_deriv p h0 (fun y hy => (h y hy).smooth) (fun y hy => (h y hy).clear)
    (fun y hy => (h y hy).positions (hz _ hy)) (fun y hy => (h y hy).velocity (hz _ hy)) hr

end Bianchi32.Quant


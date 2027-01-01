module
public import Bianchi51.PassageLimit

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Transport Bianchi32.Flight Set Filter
open BianchiZero BianchiAttractor Bianchi32.Free Bianchi32.Flight.TrueFrame
open Bianchi32.Flight.Passage
open BianchiPast (Sector)
open scoped Topology

/-- Every interior point of the reflected shear chord is realized by a
one-wall state in the closed set containing the forward trajectories.
The initial inside point gives a positive macroscopic entry time. -/
theorem passage {i : Wall} {Y P : W} {K : Set State}
    {d : ℕ → Data} {T : ℕ → ℝ} (hk : IsClosed K) (ht : Tendsto T atTop atTop)
    (ha : AtRay d T Y P) (hy : Inside Y) (hr : Regular P)
    (hr' : Regular (unitDir (reflect i P))) (hh : SimpleHit i Y P)
    (hK : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → orbit (d n).val t ∈ K) :
    Chord K i P := by
  obtain ⟨hi,h,hh,hit,sep⟩ := hh
  obtain ⟨L,H⟩ := scale_available ht
  obtain ⟨s,hs,hs',hcut⟩ := Flight.enter H ha (clear_of_inside H ha hy) hr hh hi hit sep
  obtain ⟨b,hb,_,hOut⟩ := Flight.pass i H hs' hr hr' hi hit sep (by simpa using hcut)
  refine Traversal.chord H hk hs' hr hr' hi sep hb hOut ?_
  filter_upwards [limit_nonneg H hh hs,hK] with n hn hK t ht
  rw [run_advance]
  exact hK _ (add_nonneg hn ht)

end Bianchi51

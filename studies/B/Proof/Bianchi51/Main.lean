module
public import Bianchi51.Steer
public import Bianchi51.Sample
public import Bianchi51.Slices
public import Bianchi51.Passage
public import Bianchi51.Essential
public import Bianchi51.Target
public import Bianchi51.Chords
public import Bianchi51.Launch
public import Bianchi51.Route

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

open BianchiZero BianchiPast BianchiAttractor Bianchi32.Transport Bianchi32.Flight MeasureTheory

variable {K : Set State} {N : ℕ} {D : Set Vec} {Y P Z B : W} {i : Wall}

/-- Follow one fixed finite itinerary, then resolve the terminal passage.
The data defining the limiting ray may vary. Every one of their tails
lies in the same closed set. -/
theorem follow (hk : IsClosed K)
    (htail : ∀ x ∈ D, ∀ t : ℝ, (N:ℝ) ≤ t → orbit x t ∈ K) (hr : Realized D Y P)
    (hp : GoodPath Y P Z B) (hz : Inside Z) (hb : Regular B)
    (ho : Regular (unitDir (reflect i B))) (hh : SimpleHit i Z B) :
    Chord K i B := by
  obtain ⟨hy,d,T,ht,atR,he⟩ := hr
  obtain ⟨L,sc⟩ := scale_available ht
  let τ (n : ℕ) := (height Z - height Y)*T n
  have htau : Tendsto (fun n => τ n/T n) atTop (𝓝 (height Z - height Y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    exact (mul_div_cancel_right₀ _ (ne_of_gt hn)).symm
  have ats := Flight.propagate enter finish pass sc hp hz atR (clear_of_inside sc atR hy) htau
  apply passage hk ht ats hz hb ho hh
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ)),eventually_ge_atTop N] with n hn hn' s hs
  obtain ⟨x,hx,t,ht',heq⟩ := he n
  rw [run_advance,heq]
  exact htail _ hx _ (le_add_of_le_of_nonneg ((Nat.cast_le.mpr hn').trans ht')
    (add_nonneg (mul_nonneg (sub_nonneg.mpr (Flight.gain hp).le) hn.le) hs))

private theorem chart_direction {g : Basis2} {x : ℝ} (hd : g.den x ≠ 0) :
    unitDir (g.pt x) = unitDir (base.pt (g.frac x)) := by
  rw [←g.unit_eq 0 hd,←base.unit_eq 0 (x := g.frac x) (by simp [base,den])]
  simp [chart,base,frac,num,den]

theorem saturation : Saturation := by
  intro Wn N K hk hf htail
  obtain ⟨S,hm,hv,hreal⟩ := sample_centers Wn
  obtain ⟨q,a,b,U,hq,ha,hb,hU,hr⟩ := slice_centers hm hv hreal
  refine singles_of_chords hk hf (all_chords hk ?_)
  intro i r p s hp hs hi hh
  by_contra hn
  obtain ⟨ε,he,hl⟩ := launch hq ha hb hs
  obtain ⟨x,hx,g,hg,hd,hi',hh',hm'⟩ :=
    steer hq hU (fun x hx => (hr x hx).1.1) r hp he (chord_open hk hi hh hn)
  obtain ⟨hgen,hstart⟩ := hr x hx
  obtain ⟨C,t,u,hC,htu,h₀,h₁⟩ := hl x g hgen.1 hg hd
  rw [h₀] at hstart
  have hinit : Inside (base.leg q x t) := by
    intro j
    have hc := hstart.1 j
    rw [coord_mul] at hc
    exact pos_of_mul_pos_right hc hC.le
  have heq := chart_direction (hgen.1.den hg)
  rw [←heq] at hh' hm'
  have hend := Target.scaled (sq_pos_of_ne_zero (hq.den hg)) hi' hh'
  rw [←h₁] at hend
  have path := route hg hgen hC htu hinit hend.1
  have hm := Target.scaled hC hend.1 hend.2
  apply hm'
  refine follow hk htail hstart path hm.1 (hgen.1.regular hg) ?_ hm.2
  rw [Route.reflect_direction hg]
  exact hgen.1.regular (g.valid_mirror hg i)

/-- The essential past attractor of the expanding vacuum data is exactly
the Kasner circle and all three families of single transitions. -/
theorem essential_attractor : essential = singles := essential_eq saturation

/-- Almost every individual orbit has the entire single-transition
attractor after adjoining its image under the joint sign symmetry. -/
theorem typical_attractor :
    ∀ᵐ x ∂volume, x ∈ luData →
      omegaSet (orbit x) ∪ flip '' omegaSet (orbit x) = singles :=
  saturation_ae saturation

/-- Even before taking a closure, the union over any full-volume family
of initial states contains all single transitions in both signs. -/
theorem unavoidable {G : Set InitialState}
    (hG : volume {x : Vec | x ∈ luData ∧ stateOf x ∉ Subtype.val '' G} = 0) :
    singles ⊆ limitsFrom G :=
  singles_subset_limitsFrom saturation hG

end Bianchi51

module
public import Nonlinear.Signs

@[expose] public section
noncomputable section
namespace Nonlinear
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter MeasureTheory
open scoped Topology

open Gate Ehlers

/-! Compact-open smooth topology on the actual reduced Cauchy fields.
The orbit data, measuring points and deformation parameters keep their
quantifier order. Time is oriented toward the past singularity. -/

variable {x : Bianchi32.Data} {ε : ℝ} {e : ℕ → ℝ} {y : ℕ → Bianchi32.Data}

def SmoothApproach (y : ℕ → Bianchi32.Data) (e : ℕ → ℝ)
    (x : Bianchi32.Data) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (K : Set ℝ), IsCompact K →
    TendstoUniformlyOn (fun i => iteratedDeriv k (reading (y i) (e i) 0))
      (iteratedDeriv k (reading x ε 0)) atTop K ∧
    TendstoUniformlyOn (fun i => iteratedDeriv k (fun ξ => (initialFields (y i) (e i) ξ).z))
      (iteratedDeriv k (fun ξ => (initialFields x ε ξ).z)) atTop K ∧
    TendstoUniformlyOn (fun i => iteratedDeriv k (fun ξ => (initialFields (y i) (e i) ξ).c))
      (iteratedDeriv k (fun ξ => (initialFields x ε ξ).c)) atTop K ∧
    TendstoUniformlyOn (fun i => iteratedDeriv k (fun ξ => (initialFields (y i) (e i) ξ).N))
      (iteratedDeriv k (fun ξ => (initialFields x ε ξ).N)) atTop K

theorem smooth_approach (hy : Tendsto y atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 ε)) :
    SmoothApproach y e x ε := by
  intro k K hK
  exact ⟨initial_reading hy he k hK,initial_z hy he k hK,
    initial_c hy he k hK,initial_N hy he k hK⟩

/-- Smooth approximation of a recurrent solution by settling ones.
The approximants can use exactly the same nonzero deformation parameter,
or any prescribed parameter sequence approaching the chosen parameter. -/
theorem discontinuity (hx : Typical x.val) :
    (∀ ε : ℝ, Exact x ε) ∧ Recurs x ∧ Alternates x ∧
    ∃ y : ℕ → Bianchi32.Data, Tendsto y atTop (𝓝 x) ∧
      (∀ n, y n ≠ x ∧ Quiet (y n).val ∧ Settles (y n) ∧ PositiveTail (y n) ∧
        ¬ Alternates (y n)) ∧
      ∀ ε : ℝ, ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 ε) →
        SmoothApproach y e x ε ∧ ∀ n, Exact (y n) (e n) := by
  obtain ⟨_,hr,y,hy,hu⟩ := unstable_at hx 0
  refine ⟨exact_solution x,hr,alternating hx,y,hy,?_,?_⟩
  · intro n
    obtain ⟨hne,_,hq,hs⟩ := hu n
    have hp : PositiveTail (y n) := positive_end hq
    exact ⟨hne,hq,hs,hp,fun ha => incompatible ha hp⟩
  · exact fun _ _ he => ⟨smooth_approach hy he,fun _ => exact_solution _ _⟩

/-- The spatial profile at escaping centers and the two incompatible
asymptotics in every bounded observation region hold for the same family. -/
theorem nonlinear_alternative :
    ∀ᵐ z ∂volume, z ∈ luData → ∃ x : Bianchi32.Data, x.val = z ∧
      (∀ ε : ℝ, Exact x ε) ∧ Recurs x ∧ Alternates x ∧
      (∃ (b : ℝ) (T : ℕ → ℝ), (b = 1 ∨ b = -1) ∧ Tendsto T atTop atTop ∧
        ∀ ε : ℝ, 0 < ε*b → SpatialFocus x ε b T) ∧
      ∃ y : ℕ → Bianchi32.Data, Tendsto y atTop (𝓝 x) ∧
        (∀ n, y n ≠ x ∧ Quiet (y n).val ∧ Settles (y n) ∧ PositiveTail (y n) ∧
          ¬ Alternates (y n)) ∧
        ∀ ε : ℝ, ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 ε) →
          SmoothApproach y e x ε ∧ ∀ n, Exact (y n) (e n) := by
  filter_upwards [typical] with z h hz
  let x : Bianchi32.Data := ⟨z,(h hz).positive⟩
  obtain ⟨he,hr,ha,hquiet⟩ := discontinuity (x := x) (h hz)
  obtain ⟨b,t,hb,ht,hf⟩ := recurrent_focus (x := x) (h hz)
  exact ⟨x,rfl,he,hr,ha,⟨b,t,hb,ht,fun ε hp => (hf ε hp).2⟩,hquiet⟩

end Nonlinear

module

public import Nonlinear.InitialSmooth

/-! Initial data of the transformed solutions converge in every fixed
spatial derivative uniformly on any compact set. Both the four background
parameters and the transformation parameter can vary. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {y : ι → Bianchi32.Data} {x : Bianchi32.Data}
    {e : ι → ℝ} {ε : ℝ} {K : Set ℝ}

private theorem initial_parameters (hy : Tendsto y l (𝓝 x)) (he : Tendsto e l (𝓝 ε)) :
    Tendsto (fun i => ((y i).val, e i)) l (𝓝 (x.val, ε)) :=
  ((continuous_subtype_val.tendsto x).comp hy).prodMk_nhds he

/-- Uniform convergence of the initial wave vector and every spatial derivative. -/
theorem initial_reading (hy : Tendsto y l (𝓝 x)) (he : Tendsto e l (𝓝 ε))
    (k : ℕ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => iteratedDeriv k (reading (y i) (e i) 0))
      (iteratedDeriv k (reading x ε 0)) l K := by
  simp_rw [Initial.reading_eq_U]
  exact spatial_uniform (f := Initial.U) (initial_parameters hy he) k hK
    (fun ξ _ => Initial.U_smooth x ε ξ)

/-- The initial complex twist potential, including its positive imaginary part. -/
theorem initial_z (hy : Tendsto y l (𝓝 x)) (he : Tendsto e l (𝓝 ε))
    (k : ℕ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => iteratedDeriv k (fun ξ => (initialFields (y i) (e i) ξ).z))
      (iteratedDeriv k (fun ξ => (initialFields x ε ξ).z)) l K := by
  simp_rw [Initial.fields_z]
  exact spatial_uniform (f := Initial.z) (initial_parameters hy he) k hK
    (fun _ _ => Initial.z_smooth.contDiffAt)

/-- The initial areal light speed. -/
theorem initial_c (hy : Tendsto y l (𝓝 x)) (he : Tendsto e l (𝓝 ε))
    (k : ℕ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => iteratedDeriv k (fun ξ => (initialFields (y i) (e i) ξ).c))
      (iteratedDeriv k (fun ξ => (initialFields x ε ξ).c)) l K := by
  simp_rw [Initial.fields_c]
  exact spatial_uniform (f := Initial.c) (initial_parameters hy he) k hK
    (fun ξ _ => Initial.c_smooth x ε ξ)

/-- The initial scalar N in the tilted equations. -/
theorem initial_N (hy : Tendsto y l (𝓝 x)) (he : Tendsto e l (𝓝 ε))
    (k : ℕ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => iteratedDeriv k (fun ξ => (initialFields (y i) (e i) ξ).N))
      (iteratedDeriv k (fun ξ => (initialFields x ε ξ).N)) l K := by
  simp_rw [Initial.fields_N]
  exact spatial_uniform (f := Initial.N) (initial_parameters hy he) k hK
    (fun ξ _ => Initial.N_smooth x ε ξ)

end Nonlinear

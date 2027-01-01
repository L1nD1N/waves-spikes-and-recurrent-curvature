# Mathematical and formal proof map

The [main theorem](../paper/statement.tex) is a statement about one marked linearized solution on a sequence of transverse crossings. In [Event.lean](../Proof/Repeated/Event.lean) the event argument is the tilted coordinate. The translation from the group coordinate has unit complex modulus. The [consumer check](../audit/Contract.lean) extracts simultaneous divergence of the real pair reading, the complex pair norm and the level decoder from the same incident vector.

## Logical organization

```mermaid
flowchart TD
    A["Individual homogeneous limit set"] --> T["Transverse crossings with a fixed limiting sign"]
    B["Support and clock estimates"] --> T
    B --> H["Finite propagation radius"]
    C["Occupation sampling"] --> H
    D["Full tilted equations and constraint"] --> L["Reconstruct one solution for all finite times"]
    D --> F["Continuous four-component propagator"]
    F --> V["Trace and free determinant"]
    F --> K["Composition at regular cuts"]
    V --> E["Two signed endpoint identities"]
    I["Two gauge-invariant observation matrices"] --> E
    I --> K
    E --> G["Determinant grows along selected crossings"]
    T --> G
    G --> R["Real minor and sublevel volume"]
    G --> M["Complex sublevel volume"]
    G --> U["Fixed row on a further subsequence"]
    R --> P["One real wave at prescribed events"]
    M --> P
    L --> P
    H --> P
    H -.-> Z["Compact data on the quotient line, analytic"]
    P -.-> Z
```

This diagram shows mathematical organization. The exact [module graph](../evidence/modules.dot) has edges from an importing module to an imported module. The [declaration edges](../evidence/direct-uses.tsv) and [selected shortest paths](../evidence/proof-paths.tsv) use the same direction. Dotted arrows in the diagram mark an analytic application. The finite radius is a simultaneous conclusion of the main statement and is not needed to derive the determinant.

## Where to inspect each claim

All unqualified names in the table are in `Repeated`.

| Mathematical step | Lean sources and declarations |
|---|---|
| State, time orientation and allowed data | [State](../Proof/BianchiZero/State.lean), [ratio chart](../Proof/BianchiAttractor/Ratios.lean), [Orbit](../Proof/Repeated/Orbit.lean), [Jets](../Proof/Repeated/Jets.lean). The homogeneous state has order $(x,z_H,r,b_H,n,a)$. The bridge replaces the second entry by $2-z_H$. |
| Initial constraint, spatial quotient and all-time solution | [Original tilted system](../Proof/Transition/Tilt.lean), [Restore](../Proof/Repeated/Restore.lean), [Reconstruct](../Proof/Repeated/Reconstruct.lean), [Physical](../Proof/Repeated/Physical.lean). `realization` supplies the full modes, both reconstruction equations and both rates. |
| Fixed spatial scale | [Phase](../Proof/Repeated/Phase.lean), [Trace](../Proof/Repeated/Trace.lean). `raw_deriv` removes only the phase. The choice $h=1$ is fixed throughout. |
| Evolution and determinant | [Cocycle](../Proof/Repeated/Cocycle.lean), [Liouville](../Proof/Repeated/Liouville.lean), [Weight](../Proof/Repeated/Weight.lean). `generator_trace` is in tilted time. `trace_system` accounts for the time conversion. |
| Level observation | [Optics](../Proof/Repeated/Optics.lean), [Readout](../Proof/Repeated/Readout.lean). `obs_det`, `fixedReadout_eq` and `jetDecode_realSignal` keep the signed $W$ and the relative variation of the tilt. |
| Matched area and shape | [Regular](../Proof/Repeated/Regular.lean), [FixedPair](../Proof/Repeated/FixedPair.lean). `relational_det` and `pairReadout_eq` use only a nonzero $W$ on the observation cut. |
| Composition | [Transfer](../Proof/Repeated/Transfer.lean), [RegularTransfer](../Proof/Repeated/RegularTransfer.lean), [Partition](../Proof/Repeated/Partition.lean), [Main](../Proof/Repeated/Main.lean). `two_passages` needs regularity at the middle cut. `finite_passages` uses free coordinates. `partition_chi` and `partition_pair` give the signed laws for regular measured cuts. |
| Sampling, finite radius and returns | [HorizonSample](../Proof/Repeated/HorizonSample.lean), [Horizon](../Proof/Repeated/Horizon.lean), [Visits](../Proof/Repeated/Visits.lean), [Crossings](../Proof/Repeated/Crossings.lean), [Late](../Proof/Repeated/Late.lean). The inputs include [the individual orbit theorem](../Proof/Bianchi51/Main.lean) and [occupation sampling](../Proof/Bianchi32/OccPick.lean). |
| One complex incident vector | [Typical](../Proof/Repeated/Typical.lean), [Sharp](../Proof/Repeated/Sharp.lean), [Growth](../Proof/Repeated/Growth.lean). `volume_preimage` uses the real Jacobian equal to the squared complex determinant modulus. `ae_all_fourth_pow` uses a countable approximation of the exponent. |
| A fixed component | [Direction](../Proof/Repeated/Direction.lean) and [Main](../Proof/Repeated/Main.lean). `Returns.one_channel` uses a further common subsequence and excludes a complex hyperplane. This is a separate theorem. |
| Simultaneous growth | [Augmented](../Proof/Repeated/Augmented.lean) and [Instability](../Proof/Repeated/Instability.lean). `repeated_instability` gives both complex readings and the augmented norm without any sampling positions in the input exceptional set. |
| One prescribed real event | [Minor](../Proof/Repeated/Minor.lean), [Param](../Proof/Repeated/Param.lean), [PointSlice](../Proof/Repeated/PointSlice.lean), [Slab](../Proof/Repeated/Slab.lean), [PointEstimate](../Proof/Repeated/PointEstimate.lean). The real volume bound uses a four-column minor, four bounded complementary coordinates, and an affine change on each slice. |
| Final real growth theorem | [PointTypical](../Proof/Repeated/PointTypical.lean), [PointGrowth](../Proof/Repeated/PointGrowth.lean), [Event](../Proof/Repeated/Event.lean). `Physical.event` identifies the actual real measurement. `pointwise_instability` puts the quantifiers in their final order. |

## Guard conditions

- The background clock is $S(t)=2\int_0^t(n^2+a^2)\,d\tau$. A factor of two in its definition matters in the determinant.
- A denominator is never inferred to be nonzero merely because Lean defines division at zero. Positivity on the interior, nonzero frequency and endpoint regularity supply the hypotheses. Observation singularities in a gap are allowed.
- The complex determinant in fixed group phase is frequency-independent only for measured-to-measured transfer. The free incident determinant still has frequency factors. Returning to the original tilted phase adds a phase factor of modulus one.
- The position sequence is supplied before the exceptional incident set for real point values. The level decoder instead works at all points of a single wave with the same incident exceptional set.
- The finite-dimensional system, its time derivatives and its observation formulas are formal. The [spacetime interpretation](../paper/system.tex) and [metric and localization arguments](../paper/localization.tex) are analytic.

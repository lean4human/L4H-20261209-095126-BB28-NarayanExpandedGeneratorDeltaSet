-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation

open D5.S3.Arith.Additive

private theorem euclidState_eq_upstream (e d i : ℕ) :
    NarayanExpandedDelta.euclidState e d i =
      NarayanExpandedGeneratorDeltaRefutation.euclidState e d i := by
  induction i with
  | zero =>
    simp only [NarayanExpandedDelta.euclidState,
      NarayanExpandedGeneratorDeltaRefutation.euclidState]
  | succ i ih =>
    simp only [NarayanExpandedDelta.euclidState,
      NarayanExpandedGeneratorDeltaRefutation.euclidState, ih,
      NarayanExpandedDelta.euclidStep,
      NarayanExpandedGeneratorDeltaRefutation.euclidStep]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop,
    NarayanExpandedDelta.generators, NarayanExpandedDelta.Z,
    NarayanExpandedDelta.L, NarayanExpandedDelta.delta, NarayanExpandedDelta.E,
    NarayanExpandedGeneratorDeltaRefutation.generators,
    NarayanExpandedGeneratorDeltaRefutation.Z,
    NarayanExpandedGeneratorDeltaRefutation.L,
    NarayanExpandedGeneratorDeltaRefutation.delta,
    NarayanExpandedGeneratorDeltaRefutation.E,
    NarayanExpandedGeneratorDeltaRefutation.claim, euclidState_eq_upstream] using
    NarayanExpandedGeneratorDeltaRefutation.result

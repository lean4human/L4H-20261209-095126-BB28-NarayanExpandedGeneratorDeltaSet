-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [
    wishpool_target_prop,
    NarayanExpandedDelta.generators,
    NarayanExpandedDelta.Z,
    NarayanExpandedDelta.L,
    NarayanExpandedDelta.delta,
    NarayanExpandedDelta.euclidStep,
    NarayanExpandedDelta.euclidState,
    NarayanExpandedDelta.E,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.generators,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.Z,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.L,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.delta,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.euclidStep,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.euclidState,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.E,
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.claim
  ] using
    D5.S3.Arith.Additive.NarayanExpandedGeneratorDeltaRefutation.result

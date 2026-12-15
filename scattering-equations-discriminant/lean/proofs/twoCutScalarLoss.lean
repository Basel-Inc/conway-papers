import ConwayLane.DoubleCopy.Lemmas

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

theorem Conway.Proofs.twoCutScalarLoss : Conway.Targets.twoCutScalarLoss := by
  unfold Conway.Targets.twoCutScalarLoss
  decide +kernel

#print axioms Conway.Proofs.twoCutScalarLoss

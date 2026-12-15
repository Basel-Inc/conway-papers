import ConwayLane.DoubleCopy.Lemmas

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem Conway.Proofs.orderedPhysicalSixCuts : Conway.Targets.orderedPhysicalSixCuts := by
  unfold Conway.Targets.orderedPhysicalSixCuts
  decide +kernel

#print axioms Conway.Proofs.orderedPhysicalSixCuts

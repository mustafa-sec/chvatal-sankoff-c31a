import Limit
import Optimality
#print axioms Strike.optimum
#check Conclusion.binaryChvatalSankoff
#print Conclusion.EventuallyAbove
#print Strike.expectedMass
#print axioms Conclusion.binaryChvatalSankoff
#print axioms Conclusion.estimate
#print axioms Certified.localDrift
#print axioms everyPackedRow
#print axioms Strike.beatsLedger

-- The exact earlier ledger rate is eventually beaten on ordinary tapes.
theorem exceedsPublishedLedger :
    Conclusion.EventuallyAbove 792665992 1000000000 :=
  Conclusion.binaryChvatalSankoff _ _ Strike.beatsLedger
#print axioms exceedsPublishedLedger

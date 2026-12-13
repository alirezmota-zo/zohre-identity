import Zohre.Combine
import Main

/- Main is the readable edition of lsernau/grh-lean at 72fead10.
The compressed certificate links the very same two proof constants. -/
theorem Zohre.identity : Zohre.zohreProduct Zohre.rho = 8 / 15 :=
  Zohre.conclude riemannHypothesis

#print Zohre.identity
#print axioms Zohre.identity

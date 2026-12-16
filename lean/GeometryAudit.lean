import Zohre.Geometry

/-! Audit of Appendix A. Run `lake env lean GeometryAudit.lean` after
`lake build +Zohre.Geometry`. Each theorem should depend only on
`propext`, `Classical.choice` and `Quot.sound`. -/

#print Zohre.Geometry.legU
#print Zohre.Geometry.legV
#print Zohre.Geometry.hyp
#print Zohre.Geometry.defect
#check @Zohre.Geometry.triangle
#check @Zohre.Geometry.weight_eq_neg_defect
#check @Zohre.Geometry.parabola
#check @Zohre.Geometry.cancel_defect
#check @Zohre.Geometry.defect_ne_one
#check @Zohre.Geometry.defect_two
#check @Zohre.Geometry.defect_three
#check @Zohre.Geometry.classify_geometric
#print axioms Zohre.Geometry.triangle
#print axioms Zohre.Geometry.parabola
#print axioms Zohre.Geometry.cancel_defect
#print axioms Zohre.Geometry.defect_two
#print axioms Zohre.Geometry.defect_three
#print axioms Zohre.Geometry.classify_geometric

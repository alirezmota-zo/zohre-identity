import Main
import BetaBridge

/- Source counterpart of the last term of the joined export.
   Requires a separately built GRH/grh-compact workspace on LEAN_PATH.
   The recorded joint run uses the checked kernel export, not this front end. -/
namespace Zohre.Beta
theorem height_from_external : Result := reduce LFunction_eq_zero_re
end Zohre.Beta
#print axioms Zohre.Beta.height_from_external

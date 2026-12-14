import BetaBridge

/- Deliberate negative control. With the input withheld, the reduction has
   a function type, not type Result. Run through test-withheld.sh only. -/
namespace Zohre.Beta
example (h : AllDirichlet) : Result := reduce h
example : Result := reduce
end Zohre.Beta

import Zohre.Factorisation
namespace Zohre
theorem conclude (h : RiemannHypothesis) : zohreProduct rho = 8 / 15 :=
  criterion_unconditional.2.mpr h
end Zohre

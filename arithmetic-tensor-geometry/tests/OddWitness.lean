import Capacity.Tensors
open Capacity
-- One binary 1 read as -2 + 3 at every coordinate, in budget one.
example (idx : Fin 4 → Fin 2 → Fin 2) (f : Fin 1 → Fin 4) :
    DecoupledReads idx f (fun _ => true) 1 := by
  refine ⟨1,0,3,256,fun _ => -2,fun _ => 1,by decide,by decide,by norm_num,by simp,?_,?_,?_⟩
  · apply subset_closure
    refine ⟨fun _ j _ => if j = 0 then -2 else 1, ?_⟩
    funext i
    simp
  · exact fun _ => ⟨-2, by norm_num⟩
  · intro i
    norm_num [bit]

example (idx : Fin 4 → Fin 2 → Fin 2) (f : Fin 1 → Fin 4) :
    TensorReads idx f (fun _ => true) true 1 := by
  refine ⟨1,0,1,3,256,fun _ => -2,fun _ => 1,by decide,by decide,by decide,
    by norm_num,by simp,?_,?_,?_⟩
  · apply subset_closure
    refine ⟨fun _ j _ => if j = 0 then -2 else 1, ?_⟩
    funext i
    simp
  · exact fun _ => ⟨-2, by norm_num⟩
  · intro i
    norm_num [bit]

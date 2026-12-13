import M48

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem ear_distinct (e:Ear X P i j):i≠j:=by
  obtain ⟨a,h,k⟩:=e;intro g;rw [g] at h;have :=H.pos;omega

theorem four_other (e:Ear X P i j) (k:Fin 4) :∃l:Fin 4,l≠i∧l≠j∧l≠k :=by
  have _:=H.ear_distinct e
  have t:∀i j k:Fin 4,∃l:Fin 4,l≠i∧l≠j∧l≠k:=by decide
  exact t i j k

theorem ear_single {k:Fin 4} (e:Ear X P i j) (f:Ear X P i k) : j=k:=by
  by_contra ne
  obtain ⟨l,li,lj,lk⟩:=H.four_other e k
  have ji:=(H.ear_distinct e).symm
  obtain ⟨a,ha,na⟩:=e
  obtain ⟨b,hb,nb⟩:=f
  exact H.parallel na (H.ear_values ha na li lj) (H.ear_values hb nb ji ne)
    (H.ear_values hb nb li lk)

theorem ear_swap (g:Raw X P) (e:Ear X P i j):Ear X P j i:=by
  obtain ⟨k,f⟩:=H.manufacture g j
  by_cases h:k=i
  · rwa[h] at f
  obtain ⟨l,li,lj,lk⟩:=H.four_other e k
  have kj:=(H.ear_distinct f).symm
  obtain ⟨a,ha,na⟩:=e
  obtain ⟨b,hb,nb⟩:=f
  exact (H.parallel nb (H.ear_values hb nb lj lk) (H.ear_values ha na h kj)
    (H.ear_values ha na li lj)).elim

end Peak

end Oda.Concrete.White


import M49

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem raw_fit (g:Raw X P) : ∃j:Fin 4,j≠3∧Fits X P j 3:=by
  have p(i j):Pair X P i j:=fun x=>dvd_add (g x _) (g x _)
  by_cases h:Fits X P 0 3
  · exact ⟨0,by decide,h⟩
  refine ⟨1,by decide,?_⟩
  by_contra f
  have h₁:Ear X P 0 3∨Ear X P 1 2:=by
    rcases H.bad (k:=1) (l:=2) (by intro x;rw[Fin.sum_univ_four];ring) (p _ _) h with a|a|a|a
    · exact .inl a
    · exact .inl (H.ear_swap g a)
    · exact .inr a
    exact .inr (H.ear_swap g a)
  have h₂:Ear X P 1 3∨Ear X P 0 2:=by
    rcases H.bad (k:=0) (l:=2) (by intro x;rw[Fin.sum_univ_four];ring) (p _ _) f with a|a|a|a
    · exact .inl a
    · exact .inl (H.ear_swap g a)
    · exact .inr a
    exact .inr (H.ear_swap g a)
  rcases h₁ with a|a <;> rcases h₂ with b|b
  · exact absurd (H.ear_single (H.ear_swap g a) (H.ear_swap g b)) (by decide)
  · exact absurd (H.ear_single a b) (by decide)
  · exact absurd (H.ear_single a b) (by decide)
  · exact absurd (H.ear_single (H.ear_swap g a) (H.ear_swap g b)) (by decide)

end Peak

end Oda.Concrete.White


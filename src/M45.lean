import M44

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem bad {k l:Fin 4} (hs:∀x:L4, x i+x j+x k+x l=∑ t,x t) (p:Pair X P i j)
    (hf:¬Fits X P i j) : Ear X P i j ∨ Ear X P j i ∨ Ear X P k l ∨ Ear X P l k:=by
  unfold Fits at hf
  push Not at hf
  obtain ⟨a,h⟩:=hf p
  have hm:=H.mass (X a)
  rw[H.ht,mul_one,←hs] at hm
  have aux(t:Fin 4)(e:vol X P∣ num X P (X a) t):=
    And.intro (H.same_zero e i) (And.intro (H.same_zero e j)
       (And.intro (H.same_zero e k) (H.same_zero e l)))
  have he:=exhaust H.pos (H.bound a i) (H.bound a j) (H.bound a k) (H.bound a l) hm (p _) h
    (by rintro (e|e|e|e);exact aux i e;exact aux j e;exact aux k e;exact aux l e)
  rcases he with he|he|he|he
  · exact .inl ⟨a,he⟩
  · exact .inr (.inl ⟨a,he⟩)
  · exact .inr (.inr (.inl ⟨a,he⟩))
  exact .inr (.inr (.inr ⟨a,he⟩))

theorem white_fit (g:¬Raw X P) : ∃j:Fin 4,j≠3 ∧ Fits X P j 3:=by
  obtain ⟨j,hj,p⟩:=H.white
  obtain ⟨k,l,e⟩:∃k l:Fin 4,∀x:L4,x j+x 3+x k+x l=∑t,x t:=by
    fin_cases j
    · exact ⟨1,2,by intro x;rw[Fin.sum_univ_four];ring!⟩
    · exact ⟨0,2,by intro x;rw[Fin.sum_univ_four];ring!⟩
    · exact ⟨0,1,by intro x;rw[Fin.sum_univ_four];ring!⟩
    · exact (hj rfl).elim
  refine ⟨j,hj,?_⟩
  by_contra hf
  rcases H.bad e p hf with ⟨a,h,b⟩|⟨a,h,b⟩|⟨a,h,b⟩|⟨a,h,b⟩ <;> exact H.no_ear g h b

end Peak

end Oda.Concrete.White


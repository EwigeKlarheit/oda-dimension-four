import M50

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

/-- A primitive integral level function, with both end points attained. -/
structure Layers (X:α→L4) (n:L4→+ℤ) : Prop where
  bound : ∀a,n (X a)=0 ∨ n (X a)=1
  bottom : ∃a,n (X a)=0
  top : ∃a,n (X a)=1

theorem Peak.linear (H:Peak X P) (p:Pair X P i j) :
    ∃n:L4→+ℤ, ∀x,vol X P*n x=num X P x i+num X P x j:=by
  choose f hf using p
  have add (x y:L4): f (x+y)=f x+f y:=by
    apply mul_left_cancel₀ H.pos.ne'
    rw[mul_add,←hf,←hf,←hf,map_add,Pi.add_apply,Pi.add_apply];ring
  exact ⟨⟨⟨f,by simpa using (add 0 0).symm⟩,add⟩,fun x=>(hf x).symm⟩

theorem Peak.layers (H:Peak X P) : ∃n:L4→+ℤ, Layers X n:=by
  obtain ⟨j,hj,p,hf⟩:∃j:Fin 4,j≠3∧Fits X P j 3:=by
    by_cases h:Raw X P
    · exact H.raw_fit h
    exact H.white_fit h
  obtain ⟨n,hn⟩:=H.linear p
  have eq(a)(r:ℤ)(h:num X P (X a) j+num X P (X a) 3=vol X P*r) :
      n (X a)=r:=mul_left_cancel₀ H.pos.ne' ((hn _).trans h)
  refine ⟨n,?_,?_,P 3,eq _ 1 (by simp [num_vertex,hj])⟩
  · intro a;rcases hf a with h|h
    · exact .inl (eq a _ (by rw[h,mul_zero]))
    exact .inr (eq a _ (by rw[h,mul_one]))
  by_cases h:j=0
  · exact ⟨P 1, eq _ _ (by rw[h];simp[num_vertex])⟩
  exact ⟨P 0,eq _ _ (by simp[num_vertex,h])⟩

/-- Howe's width theorem for an empty three-configuration realizing all eight parities. -/
theorem Cloud.howe [Fintype α] (H:Cloud X): ∃n:L4→+ℤ, Layers X n:=by
  obtain ⟨_,F⟩:=H.max;exact F.layers

end Oda.Concrete.White


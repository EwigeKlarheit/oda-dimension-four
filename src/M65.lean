import M64

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

structure Block (X:α→L4) (n:L4→+ℤ) (t:ℤ) (a b c d:α) : Prop where
  ab:a≠b
  ac:a≠c
  ad:a≠d
  bc:b≠c
  bd:b≠d
  cd:c≠d
  all : ∀l,n (X l)=t↔l=a∨l=b∨l=c∨l=d

theorem make_block [Fintype α] (h:Fintype.card {a:α//n (X a)=t}=4):
    ∃a b c d,Block X n t a b c d:=by
  let e:=(Fintype.equivFinOfCardEq h).symm
  let x : Fin 4→α := fun i=> (e i).val
  have inj:Function.Injective x:= fun _ _ g=>e.injective (Subtype.ext g)
  refine ⟨x 0,x 1,x 2,x 3,inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),
     inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),?_⟩
  intro l;constructor
  · intro hl
    obtain ⟨i,hi⟩:=e.surjective ⟨l,hl⟩
    have he:x i=l:=congrArg Subtype.val hi
    have :i=0∨i=1∨i=2∨i=3:=by omega
    rcases this with rfl|rfl|rfl|rfl <;> first | exact .inl he.symm | exact .inr (.inl he.symm) | exact .inr (.inr (.inl he.symm)) | exact .inr (.inr (.inr he.symm))
  rintro (rfl|rfl|rfl|rfl)
  · exact (e 0).property
  · exact (e 1).property
  · exact (e 2).property
  exact (e 3).property

end Oda.Concrete.Smooth


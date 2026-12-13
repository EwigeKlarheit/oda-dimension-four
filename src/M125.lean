import M124

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}


def Folded (D:Swing (S.plank i j 0 0) U r F b) :=
  ∃v v₁ v₂:V,∃h k g:I,∃c:ℤ,Backed D v h k ∧ S.Triangle v v₁ v₂ i k g h j 1 0 c

theorem Flank.fold (M:S.Flank i j)
    (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F)):
    ∃b,∃D:Swing (S.plank i j 0 0) U r F b,Folded D:=by
  choose D HD using form_swing M (.inl rfl) H K O P
  choose J HJ using form_swing M (.inr rfl) K H P (show Orders (S.plank i j 0 0) U r (- -F) by rw[neg_neg];exact O)
  obtain ⟨hne,v,hi,hj⟩:=M
  obtain ⟨h,k,Y⟩:=board_of hne hi hj
  have hn:¬∀b,∃p,RailEnd J (D b) p:=Y.no_rails D J O P (fun b=>(HJ b).bottom D O)
  obtain ⟨b,hb⟩:=not_forall.mp hn
  obtain ⟨v,h,k,Z⟩:=HD b
  obtain ⟨v₁,v₂,g,c,G⟩:=Z.collapse O P J HJ hb
  exact ⟨b,D b,v,v₁,v₂,h,k,g,c,Z,G⟩

end Oda.Concrete.Smooth


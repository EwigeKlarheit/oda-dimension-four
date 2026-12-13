import M103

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

theorem Board.strides (M:S.Board v i j h k)
    (D:∀b,Swing (S.plank i j t 0) U r F b)
    (J:∀b,Swing E U s F' b)
    (O:Orders (S.plank i j t 0) U r (-F'))
    (H:∀b,∃p,RailEnd D (J b) p) :
    ∃l,∀b,Stride (S.plank i j t 0) ((D b).which l) (J l).step:=by
  obtain ⟨p,P⟩:=H true
  obtain ⟨q,Q⟩:=H false
  have h₁:Shield (S.plank i j t 0) (tips D true) (tips D false)
      (J true).forward (J false).forward p (J true).step:=by
    refine ⟨P.left,P.right,(J true).sideeq,?_,?_⟩
    · rintro _ ⟨b,rfl⟩
      exact ⟨(D b).high.1,P.cap b⟩
    rintro _ ⟨b,rfl⟩
    refine ⟨(J false).orders O p ⟨P.left,P.above⟩ _ ⟨(D b).low.1,(D b).cut⟩,
      (J false).orders O _ ⟨P.right,P.below⟩ _ ⟨(D b).low.1,(D b).cut⟩⟩
  have h₂:Shield (S.plank i j t 0) (tips D false) (tips D true)
      (-(J false).forward) (-(J true).forward) q (J false).step:=by
    refine ⟨Q.left,Q.right,by rw[AddMonoidHom.neg_apply,(J false).sideeq,neg_zero],?_,?_⟩
    · rintro _ ⟨b,rfl⟩
      exact ⟨(D b).low.1,Q.cap b⟩
    rintro _ ⟨b,rfl⟩
    exact ⟨neg_lt_neg ((J true).orders O _ ⟨(D b).high.1,(D b).up⟩ _ ⟨Q.left,Q.above⟩),
      neg_lt_neg ((J true).orders O _ ⟨(D b).high.1,(D b).up⟩ _ ⟨Q.right,Q.below⟩)⟩
  rcases M.chord h₁ h₂ ⟨_,false,rfl⟩ ⟨_,true,rfl⟩ (J true).inc (J false).inc with h|h
  · exact ⟨true,fun b=>h _ ⟨b,rfl⟩⟩
  exact ⟨false,fun b=>h _ ⟨b,rfl⟩⟩

theorem Board.no_rails (M:S.Board v i j h k)
    (D:∀b,Swing (S.plank i j 0 0) U r F b)
    (J:∀b,Swing (S.plank i j 1 0) U s (-F) b)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F))
    (H:∀b,∃p,RailEnd D (J b) p) (K:∀b,∃p,RailEnd J (D b) p):False:=by
  obtain ⟨l,hl⟩:=M.strides D J (by rwa[neg_neg]) H
  obtain ⟨b,hb⟩:=M.strides J D P K
  exact (D b).compete (J l) O P (hl b) (hb l)

end Oda.Concrete.Smooth


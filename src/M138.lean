import M137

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


theorem Flank.block (M:S.Flank i j) (R:S.Outside z i)
    (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.shelf i j 0) U r F) (P:Orders (S.shelf i j 1) U s (-F)):False:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,Y⟩:=M.fold H K O.floor P.floor
  exact Y.no_segment H K O P R

omit [Fintype I] in
theorem shelf_deck (S:Smooth V I) (i j:I) (t:ℤ) : S.shelf i j t⊆S.deck i t:=
  Set.union_subset (S.plank_deck i j t 0) (S.plank_deck i j t 1)

theorem local_planes (S:Smooth V I) (R:S.Outside z i) (hq:S.Loud i Q)
    (hx:Turns (S.deck i 0) U r Q) (hy:Turns (S.deck i 1) U s Q)
    (A:Orders (crown (S.deck i 0) Q) U r F) (E:Orders (crown (S.deck i 1) Q) U s (-F)):
    ∃j,S.Flank i j ∧ (∀t:ℤ,t=0 ∨ t=1 → crown (S.deck i t) Q = S.plank i j t 0) ∧
     (¬(Orders (S.plank i j 0 0 ∪ S.plank i j 0 1) U r F ∧
       Orders (S.plank i j 1 0 ∪ S.plank i j 1 1) U s (-F))):=by
  obtain ⟨v,j,h,k,M⟩:=loud_roof hq
  exact ⟨j,M.flank,(M.facets hx hy A E).1,fun ⟨o,p⟩=>M.flank.block R
    (M.facet (.inl rfl) hx) (M.facet (.inr rfl) hy) o p⟩

theorem Outside.no_orders (R:S.Outside z i)
    (HA:Rise (S.deck i 0) U r) (HE:Rise (S.deck i 1) U s)
    (OA:Orders (S.deck i 0) U r F) (OE:Orders (S.deck i 1) U s (-F)):False:=by
  obtain ⟨j,M,H,K⟩:=common_plane HA HE OA OE
  exact M.block R H K (OA.narrow (S.shelf_deck i j 0)) (OE.narrow (S.shelf_deck i j 1))

end Oda.Concrete.Smooth


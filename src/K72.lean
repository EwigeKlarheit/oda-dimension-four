import K71

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def Final (S : Smooth V I) (i j : I) :=
  ∀ g, i≠g → j≠g → ∀ T, S.Collar g T → i∈T ∨ j∈T → ¬ S.Fresh g T

universe u

def Pinned (I : Type u) [Fintype I] :=
  ∀ (V : Finset L4) (S : Smooth V I) (z : L4) (i j : I),
    S.Near z i j → i≠j → S.meet i j → S.MixedHit z i j

def Bare (I : Type u) [Fintype I] :=
  ∀ (V : Finset L4) (S : Smooth V I) (z : L4) (i j : I),
    S.Near z i j → i≠j → S.meet i j → S.Final i j → S.MixedHit z i j

theorem remove_at (H : ∀ (I : Type u) [Fintype I], Bare I) (n : ℕ) :
    ∀ (I : Type u) [Fintype I], Fintype.card I=n → Pinned I := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ hn V S z i j hz he hm
    by_cases hf : S.Final i j
    · exact H I V S z i j hz he hm hf
    unfold Final at hf
    push Not at hf
    obtain ⟨g,hi,hj,T,L,ht,R⟩ := hf
    apply L.return_hit R hi hj ht
    have hs : Fintype.card (Rest g)<n := hn ▸ rest_size g
    exact ih _ hs (Rest g) rfl _ (L.trim R) z _ _ (L.remain R hi hj hz)
      (fun e => he (congrArg Subtype.val e)) (L.retain R hi hj hm)

theorem pinned_of_bare (H : ∀ (I : Type u) [Fintype I], Bare I)
    (I : Type u) [Fintype I] : Pinned I := remove_at H _ I rfl

theorem last_of_pinned (H : Pinned I) (S : Smooth V I) : S.lastInside := by
  rintro z _ hd _ _ _ ⟨i,j,hi,hj,hn,_,hm⟩
  exact (H V S z i j ⟨hi,hj,hd⟩ (fun e=>hn (congrArg S.row e)) hm).split

end Oda.Concrete.Smooth


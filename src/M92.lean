import M91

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

def Scope (A:Set L4) (z f:L4) (r:ℝ) :=
  ∀F:Tone,∀t:ℝ,(∀x∈A,F x≤t)→F z+r*F f≤t

def Stride (A:Set L4) (z f:L4) :=
  ∃l r:ℝ,l+1≤r ∧ Scope A z f l ∧ Scope A z f r

theorem Stride.neg (H:Stride A z f):Stride A z (-f):=by
  obtain ⟨s,t,h,hs,ht⟩:=H
  refine ⟨-t,-s,by linarith only [h],fun F u h₁=>?_,fun F u h₁=>?_⟩
  · rw[map_neg,neg_mul_neg];exact ht F u h₁
  rw[map_neg,neg_mul_neg];exact hs F u h₁

theorem Stride.down (H:Stride A z f) (hz:Summit A U z) (hf:0<U f):Scope A z f (-1):=by
  obtain ⟨s,t,h,hs,ht⟩:=H
  have hn:t≤0:=by
    have hu:=ht U (U z) hz.2
    by_contra! h₁
    linarith only [hu,mul_pos h₁ hf]
  intro F u h₁
  rcases le_total 0 (F f) with h₂|h₂
  · linarith only [h₁ z hz.1,h₂]
  linarith only [hs F u h₁,mul_le_mul_of_nonpos_right (show s≤-1 by linarith only [h,hn]) h₂]

omit [Fintype I] in
theorem Scope.plank (H:Scope (S.plank i j t m) z f (-1)) (hz:z∈S.plank i j t m)
    (hf:S.Walk i j f):z-f∈S.plank i j t m:=by
  refine ⟨(S.sl_iff _).mpr (fun k=>?_),?_,?_⟩
  · have ht:=H (asTone (S.row k)) (S.height k) (fun x hx=>by
      have h:=(S.sl_iff _).mp hx.1 k
      rw[asTone_at];exact_mod_cast sub_nonneg.mp h)
    rw [asTone_at,asTone_at,neg_one_mul,←sub_eq_add_neg] at ht
    unfold sl;rw [map_sub];exact sub_nonneg.mpr (by exact_mod_cast ht)
  · rw [←hz.2.1];unfold sl;rw [map_sub,hf.1,sub_zero]
  rw [←hz.2.2];unfold sl;rw [map_sub,hf.2,sub_zero]

end Oda.Concrete.Smooth


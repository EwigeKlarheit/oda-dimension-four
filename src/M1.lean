import L86

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

def Zone (S:Smooth V I) (z:L4) (i:I) (c:Bool) (p:R4) :=
  S.val p i=0 ∧ (if c then embed z-p else p) ∈ hull V

def Legal (S:Smooth V I) (z:L4) (i:I) (c:Bool) (n:L4 →+ ℤ) (t:ℤ) :=
  ∀p, S.Zone z i c p → extend n p<t

def Bars (S:Smooth V I) (i:I) (N:α→L4 →+ ℤ) (T:α→ℤ) :=
  ∀x:L4, S.sl i x=0 → ∃a:α,T a≤N a x

structure Seal (S:Smooth V I) (z:L4) (i:I) (B:α→Bool) (N:α→L4 →+ ℤ) (T:α→ℤ) : Prop where
  valid : ∀a, S.Legal z i (B a) (N a) (T a)
  bars : S.Bars i N T

def Aim (S:Smooth V I) (i:I) (N:α→L4 →+ ℤ) :=
  ∀d:R4,d≠0 → S.normal i d=0 → ∃a:α,extend (N a) d<0

def Fit (S:Smooth V I) (i:I) (N:α→L4 →+ ℤ) (T:α→ℤ) (a:α) (x:L4) :=
  S.sl i x=0 ∧ ∀b,b≠a→N b x<T b

structure Contact (S:Smooth V I) (i:I) (N:α→L4 →+ ℤ) (T:α→ℤ) (a:α) (x:L4) : Prop where
  fit : S.Fit i N T a x
  eq : N a x=T a

structure Team (S:Smooth V I) (z:L4) (i:I) (B:α→Bool) (N:α→L4 →+ ℤ) (T:α→ℤ)
    (X:α→L4) : Prop extends S.Seal z i B N T where
  hit : ∀a,S.Contact i N T a (X a)

omit [Fintype I] in
theorem Legal.le (H:S.Legal z i c n t) {t':ℤ} (ht:t≤t') : S.Legal z i c n t' :=
  fun p hp=>(H p hp).trans_le (Int.cast_le.mpr ht)

omit [Fintype I] in
theorem Legal.site (H:S.Legal z i c n t) (hx:S.Zone z i c (embed x)) : n x<t:=by
  have :=H _ hx
  rw [extend_at] at this;exact_mod_cast this

omit [Fintype I] in
theorem Contact.le (H:S.Contact i N T a x) (b:α): N b x≤T b:=by
  by_cases ha:b=a
  · rw [ha,H.eq]
  exact (H.fit.2 b ha).le

omit [Fintype I] in
theorem Bars.lower (H:S.Bars i N T) (F:S.Fit i N T a x) : T a≤N a x:=by
  obtain ⟨b,hb⟩:=H _ F.1
  by_cases he:b=a
  · rwa [he] at hb
  exact (hb.not_gt (F.2 b he)).elim

end Oda.Concrete.Smooth


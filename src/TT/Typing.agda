module TT.Typing where

open import OpsNotation
open import TT.Syntax
open import TT.Ops

var-typ : {Γ : Ctx} (v : Var Γ) → Typ Γ
var-typ (z {Γ} {A})   = A [ wkn A ]
var-typ (s {Γ} {A} v) = var-typ v [ wkn A ]

data _⊢_≡_    : (Γ : Ctx) (A B : Typ Γ) → Set
data _⊢_≡_∷_  : (Γ : Ctx) (t u : Trm Γ) (A : Typ Γ) → Set

infix 4 _⊢_≡_
infix 4 _⊢_≡_∷_

data _⊢ : (Γ : Ctx) → Set
data _⊢_ : (Γ : Ctx) (A : Typ Γ) → Set
data _⊢_∷_ : (Γ : Ctx) (t : Trm Γ) (A : Typ Γ) → Set

infix 4 _⊢
infix 4 _⊢_
infix 4 _⊢_∷_

data _⊢_≡_ where
  -- generators: none at the moment

  -- reflexive closure
  refl : {Γ : Ctx}   → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → Γ ⊢ A ≡ A

  -- transitive closure
  trans : {Γ : Ctx}   → Γ ⊢
        → {A : Typ Γ} → Γ ⊢ A
        → {B : Typ Γ} → Γ ⊢ B
        → {C : Typ Γ} → Γ ⊢ C
        → Γ ⊢ A ≡ B
        → Γ ⊢ B ≡ C
        → Γ ⊢ A ≡ C

  -- symmetric closure
  symm : {Γ : Ctx}   → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → {B : Typ Γ} → Γ ⊢ B
       → Γ ⊢ A ≡ B
       → Γ ⊢ B ≡ A

  -- congruence closure
  Π₁ : {Γ : Ctx}         → Γ ⊢
     → {A B : Typ Γ}     → Γ ⊢ A → Γ ⊢ B → Γ ⊢ A ≡ B
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → Γ ⊢ Π A F ≡ Π B (F [ rew A B ])
  Π₂ : {Γ : Ctx}           → Γ ⊢
     → {A : Typ Γ}         → Γ ⊢ A
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F
                           → Γ , A ⊢ G
                           → Γ , A ⊢ F ≡ G
     → Γ ⊢ Π A F ≡ Π A G
  E  : {Γ : Ctx}     → Γ ⊢
     → {t u : Trm Γ} → Γ ⊢ t ∷ U
                     → Γ ⊢ u ∷ U
                     → Γ ⊢ t ≡ u ∷ U
     → Γ ⊢ E t ≡ E u

data _⊢_≡_∷_ where
  -- generators
  β : {Γ : Ctx}         → Γ ⊢
    → {A : Typ Γ}       → Γ ⊢ A
    → {F : Typ (Γ , A)} → Γ , A ⊢ F
    → {f : Trm (Γ , A)} → Γ , A ⊢ f ∷ F
    → {t : Trm Γ}       → Γ ⊢ t ∷ A
    → Γ ⊢ · A F (ƛ A F f) t
        ≡ f [ sub t ]
        ∷ F [ sub t ]
  η : {Γ : Ctx}         → Γ ⊢
    → {A : Typ Γ}       → Γ ⊢ A
    → {F : Typ (Γ , A)} → Γ , A ⊢ F
    → {f : Trm Γ}       → Γ ⊢ f ∷ Π A F
    → Γ ⊢ f
        ≡ ƛ A F (· (A [ wkn A ]) (F [ wkn A , A ]) (f [ wkn A ]) (` (A [ wkn A ]) z))
        ∷ Π A F

  -- reflexive closure
  refl : {Γ : Ctx}   → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → {t : Trm Γ} → Γ ⊢ t ∷ A
       → Γ ⊢ t ≡ t ∷ A

  -- transitive closure
  trans : {Γ : Ctx}   → Γ ⊢
        → {A : Typ Γ} → Γ ⊢ A
        → {s : Trm Γ} → Γ ⊢ s ∷ A
        → {t : Trm Γ} → Γ ⊢ t ∷ A
        → {u : Trm Γ} → Γ ⊢ u ∷ A
        → Γ ⊢ s ≡ t ∷ A
        → Γ ⊢ t ≡ u ∷ A
        → Γ ⊢ s ≡ u ∷ A

  -- symmetric closure
  symm : {Γ : Ctx} → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → {t : Trm Γ} → Γ ⊢ t ∷ A
       → {u : Trm Γ} → Γ ⊢ u ∷ A
       → Γ ⊢ t ≡ u ∷ A
       → Γ ⊢ u ≡ t ∷ A

  -- congruence closure
  conv : {Γ : Ctx}     → Γ ⊢
       → {A B : Typ Γ} → Γ ⊢ A
                       → Γ ⊢ B
                       → Γ ⊢ A ≡ B
       → {t : Trm Γ}   → Γ ⊢ t ∷ A
       → {u : Trm Γ}   → Γ ⊢ u ∷ A
                       → Γ ⊢ t ≡ u ∷ A
       → Γ ⊢ t ≡ u ∷ B

  -- congruence closure: minimal dependent type theory
  ƛ₁ : {Γ : Ctx}         → Γ ⊢
     → {A B : Typ Γ}     → Γ ⊢ A
                         → Γ ⊢ B
                         → Γ ⊢ A ≡ B
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f : Trm (Γ , A)} → Γ , A ⊢ f ∷ F
     → Γ ⊢ ƛ A F f ≡ ƛ B (F [ rew A B ]) (f [ rew A B ]) ∷ Π A F
  ƛ₂ : {Γ : Ctx}           → Γ ⊢
     → {A : Typ Γ}         → Γ ⊢ A
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F
                           → Γ , A ⊢ G
                           → Γ , A ⊢ F ≡ G
     → {f : Trm (Γ , A)}   → Γ , A ⊢ f ∷ F
     → Γ ⊢ ƛ A F f ≡ ƛ A G f ∷ Π A F
  ƛ₃ : {Γ : Ctx}           → Γ ⊢
     → {A : Typ Γ}         → Γ ⊢ A
     → {F : Typ (Γ , A)}   → Γ , A ⊢ F
     → {f g : Trm (Γ , A)} → Γ , A ⊢ f ∷ F
                           → Γ , A ⊢ g ∷ F
                           → Γ , A ⊢ f ≡ g ∷ F
     → Γ ⊢ ƛ A F f ≡ ƛ A F g ∷ Π A F
  ·₁ : {Γ : Ctx}         → Γ ⊢
     → {A C : Typ Γ}     → Γ ⊢ A
                         → Γ ⊢ C
                         → Γ ⊢ A ≡ C
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f : Trm Γ}       → Γ ⊢ f ∷ Π A F
     → {t : Trm Γ}       → Γ ⊢ t ∷ A
     → Γ ⊢ · A F f t ≡ · C (F [ rew A C ]) f t ∷ F [ sub t ]
  ·₂ : {Γ : Ctx}           → Γ ⊢
     → {A : Typ Γ}         → Γ ⊢ A
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F
                           → Γ , A ⊢ G
                           → Γ , A ⊢ F ≡ G
     → {f : Trm Γ}         → Γ ⊢ f ∷ Π A F
     → {t : Trm Γ}         → Γ ⊢ t ∷ A
     → Γ ⊢ · A F f t ≡ · A G f t ∷ F [ sub t ]
  ·₃ : {Γ : Ctx}         → Γ ⊢
     → {A : Typ Γ}       → Γ ⊢ A
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f g : Trm Γ}     → Γ ⊢ f ∷ Π A F
                         → Γ ⊢ g ∷ Π A F
                         → Γ ⊢ f ≡ g ∷ Π A F
     → {t : Trm Γ}       → Γ ⊢ t ∷ A
     → Γ ⊢ · A F f t ≡ · A F g t ∷ F [ sub t ]
  ·₄ : {Γ : Ctx}         → Γ ⊢
     → {A : Typ Γ}       → Γ ⊢ A
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f : Trm Γ}       → Γ ⊢ f ∷ Π A F
     → {t u : Trm Γ}     → Γ ⊢ t ∷ A
                         → Γ ⊢ u ∷ A
                         → Γ ⊢ t ≡ u ∷ A
     → Γ ⊢ · A F f t ≡ · A F f u ∷ F [ sub t ]

data _⊢ where
  [◆] : ◆ ⊢
  [,] : {Γ : Ctx}   → Γ ⊢
      → {A : Typ Γ} → Γ ⊢ A
      → Γ , A ⊢

data _⊢_ where
  -- minimal dependent type theory
  [Π] : {Γ : Ctx}         → Γ ⊢
      → {A : Typ Γ}       → Γ ⊢ A
      → {F : Typ (Γ , A)} → Γ , A ⊢ F
      → Γ ⊢ Π A F
  [U] : {Γ : Ctx} → Γ ⊢
      → Γ ⊢ U
  [E] : {Γ : Ctx}   → Γ ⊢
      → {t : Trm Γ} → Γ ⊢ t ∷ U
      → Γ ⊢ E t

data _⊢_∷_ where
  conv : {Γ : Ctx}   → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → {B : Typ Γ} → Γ ⊢ B
       → {t : Trm Γ} → Γ ⊢ t ∷ A
                     → Γ ⊢ A ≡ B
       → Γ ⊢ t ∷ B
  [`] : {Γ : Ctx}   → Γ ⊢
      → {A : Typ Γ} → Γ ⊢ A
      → {v : Var Γ} → Γ ⊢ var-typ v ≡ A
      → Γ ⊢ ` A v ∷ A
      
  -- minimal dependent type theory
  [ƛ] : {Γ : Ctx}         → Γ ⊢
      → {A : Typ Γ}       → Γ ⊢ A
      → {F : Typ (Γ , A)} → Γ , A ⊢ F
      → {f : Trm (Γ , A)} → Γ , A ⊢ f ∷ F
      → Γ ⊢ ƛ A F f ∷ Π A F
  [·] : {Γ : Ctx}         → Γ ⊢
      → {A : Typ Γ}       → Γ ⊢ A
      → {F : Typ (Γ , A)} → Γ , A ⊢ F
      → {f : Trm Γ}       → Γ ⊢ f ∷ Π A F
      → {t : Trm Γ}       → Γ ⊢ t ∷ A
      → Γ ⊢ · A F f t ∷ F [ sub t ]

data _⊢_∷ops : {knd : OpKnd} (Γ : Ctx) (σ : Ops knd Γ) → Set
infix 4 _⊢_∷ops

data _⊢_∷ops where
  [wkn] : {Γ : Ctx} {A : Typ Γ}
        → Γ ⊢ → Γ ⊢ A
        → Γ ⊢ wkn A ∷ops
  [sub] : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ}
        → Γ ⊢ → Γ ⊢ A → Γ ⊢ t ∷ A
        → Γ , A ⊢ sub t ∷ops
  [rew] : {Γ : Ctx} {A B : Typ Γ}
        → Γ ⊢ → Γ ⊢ A → Γ ⊢ B → Γ ⊢ B ≡ A
        → Γ , A ⊢ rew A B ∷ops
  [,]   : {knd : OpKnd}
        → {Γ : Ctx} {σ : Ops knd Γ} {A : Typ Γ}
        → Γ ⊢ → Γ ⊢ σ ∷ops → Γ ⊢ A
        → Γ , A ⊢ σ , A ∷ops

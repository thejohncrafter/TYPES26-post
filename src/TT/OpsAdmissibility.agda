module TT.OpsAdmissibility where

open import Relation.Binary.HeterogeneousEquality
  using (_≅_; refl; ≅-to-≡)
  renaming (sym to ≅-symm)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import OpsNotation
open import TT.Syntax
open import TT.Ops
open import TT.Typing

open import TT.HEqLemmas
open import TT.Telescope
open import TT.OpsChain
open import TT.SyntacticLemmas

private
  typ-≡-of-≅
    : {Γ : Ctx}   → Γ ⊢
    → {A : Typ Γ}
    → {B : Typ Γ} → Γ ⊢ B
    → A ≅ B
    → Γ ⊢ A ≡ B
  typ-≡-of-≅ Γ⊢ ⊢B refl = refl Γ⊢ ⊢B

  cast-typ-eqv
    : {Γ : Ctx}
    → {A B : Typ Γ}
    → {C D : Typ Γ}
    → A ≅ C → B ≅ D
    → Γ ⊢ A ≡ B
    → Γ ⊢ C ≡ D
  cast-typ-eqv refl refl A≡B = A≡B

  cast-trm-eqv
    : {Γ : Ctx}
    → {t u : Trm Γ} {A : Typ Γ}
    → {τ ω : Trm Γ} {B : Typ Γ}
    → t ≅ τ → u ≅ ω → A ≅ B
    → Γ ⊢ t ≡ u ∷ A
    → Γ ⊢ τ ≡ ω ∷ B
  cast-trm-eqv refl refl refl t≡u = t≡u

  cast-typ-typing
    : {Γ : Ctx}
    → {A : Typ Γ}
    → {B : Typ Γ}
    → A ≅ B
    → Γ ⊢ A
    → Γ ⊢ B
  cast-typ-typing refl ⊢A = ⊢A

  cast-trm-typing
    : {Γ : Ctx}
    → {t : Trm Γ} {A : Typ Γ}
    → {u : Trm Γ} {B : Typ Γ}
    → t ≅ u → A ≅ B
    → Γ ⊢ t ∷ A
    → Γ ⊢ u ∷ B
  cast-trm-typing refl refl t∷ = t∷

{- *** -}

data SubRes-Typing {Γ : Ctx} (A : Typ Γ) : (x : Var Γ ⊎ Trm Γ) → Set where
  inl : {v : Var Γ} → var-typ v ≅ A      → SubRes-Typing A (inj₁ v)
  inr : {t : Trm Γ} → Γ ⊢ A → Γ ⊢ t ∷ A  → SubRes-Typing A (inj₂ t)

data RewRes-Typing {Γ : Ctx} (v : Var Γ) (A : Typ Γ) : Set where
  inj₁ : var-typ v ≅ A → RewRes-Typing v A
  inj₂ : Γ ⊢ var-typ v
       → Γ ⊢ A
       → Γ ⊢ var-typ v ≡ A
       → RewRes-Typing {Γ} v A

opres-typing : (knd : OpKnd) {Γ : Ctx} (x : opres knd Γ) (A : Typ Γ) → Set
opres-typing Wkn v A = var-typ v ≅ A
opres-typing Sub x A = SubRes-Typing A x
opres-typing Rew v A = RewRes-Typing v A

{- *** -}

ops-typ-eqv : {knd : OpKnd} {Γ : Ctx} {A B : Typ Γ}             {σ : Ops knd Γ} (A≡B : Γ ⊢ A ≡ B)     (⊢σ∷ : Γ ⊢ σ ∷ops) → Γ [ σ ] ⊢ A [ σ ] ≡ B [ σ ]
ops-trm-eqv : {knd : OpKnd} {Γ : Ctx} {t u : Trm Γ} {A : Typ Γ} {σ : Ops knd Γ} (t≡u : Γ ⊢ t ≡ u ∷ A) (⊢σ∷ : Γ ⊢ σ ∷ops) → Γ [ σ ] ⊢ t [ σ ] ≡ u [ σ ] ∷ A [ σ ]

instance
  denote-ops-typ-eqv : {knd : OpKnd} {Γ : Ctx} {A B : Typ Γ}             {σ : Ops knd Γ} → OpsNotation (Γ ⊢ A ≡ B)     (λ _ → Γ ⊢ σ ∷ops) (λ _ _ → Γ [ σ ] ⊢ A [ σ ] ≡ B [ σ ])
  _[_] ⦃ denote-ops-typ-eqv ⦄ = ops-typ-eqv
  denote-ops-trm-eqv : {knd : OpKnd} {Γ : Ctx} {t u : Trm Γ} {A : Typ Γ} {σ : Ops knd Γ} → OpsNotation (Γ ⊢ t ≡ u ∷ A) (λ _ → Γ ⊢ σ ∷ops) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ≡ u [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-ops-trm-eqv ⦄ = ops-trm-eqv

ops-ctx-typing : {knd : OpKnd} {Γ : Ctx} {σ : Ops knd Γ} → Γ ⊢ → Γ ⊢ σ ∷ops → Γ [ σ ] ⊢
ops-typ-typing : {knd : OpKnd} {Γ : Ctx} {A : Typ Γ} {σ : Ops knd Γ} → Γ ⊢ A → Γ ⊢ σ ∷ops → Γ [ σ ] ⊢ A [ σ ]
ops-trm-typing : {knd : OpKnd} {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Ops knd Γ} → Γ ⊢ t ∷ A → Γ ⊢ σ ∷ops → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ]

instance
  denote-ops-ctx-typing : {knd : OpKnd} {Γ : Ctx} {σ : Ops knd Γ} → OpsNotation (Γ ⊢) (λ _ → Γ ⊢ σ ∷ops) (λ _ _ → Γ [ σ ] ⊢)
  _[_] ⦃ denote-ops-ctx-typing ⦄ = ops-ctx-typing
  denote-ops-typ-typing : {knd : OpKnd} {Γ : Ctx} {A : Typ Γ} {σ : Ops knd Γ} → OpsNotation (Γ ⊢ A) (λ _ → Γ ⊢ σ ∷ops) (λ _ _ → Γ [ σ ] ⊢ A [ σ ])
  _[_] ⦃ denote-ops-typ-typing ⦄ = ops-typ-typing
  denote-ops-trm-typing : {knd : OpKnd} {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Ops knd Γ} → OpsNotation (Γ ⊢ t ∷ A) (λ _ → Γ ⊢ σ ∷ops) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-ops-trm-typing ⦄ = ops-trm-typing

{- *** -}

opres-typing^zro : (knd : OpKnd) {Γ : Ctx} (A : Typ Γ) → opres-typing knd (opres^zro A) (A [ wkn A ])
opres-typing^zro Wkn A = refl
opres-typing^zro Sub A = inl refl
opres-typing^zro Rew A = inj₁ refl

opres-typing^nxt : (knd : OpKnd)
                 → {Γ : Ctx} {A T : Typ Γ} {x : opres knd Γ}
                 → Γ ⊢ → Γ ⊢ A
                 → opres-typing knd x T
                 → opres-typing knd (opres^nxt x A) (T [ wkn A ])
opres-typing^nxt Wkn Γ⊢ ⊢A refl                   = refl
opres-typing^nxt Sub Γ⊢ ⊢A (inl refl)             = inl refl
opres-typing^nxt Sub Γ⊢ ⊢A (inr ⊢T t∷)            = inr (⊢T [ [wkn] Γ⊢ ⊢A ]) (t∷ [ [wkn] Γ⊢ ⊢A ])
opres-typing^nxt Rew Γ⊢ ⊢A (inj₁ typv≡A)          = inj₁ (≅-ops-typ refl typv≡A refl)
opres-typing^nxt Rew Γ⊢ ⊢A (inj₂ ⊢typv ⊢T typv≡T) = inj₂ (⊢typv [ [wkn] Γ⊢ ⊢A ]) (⊢T [ [wkn] Γ⊢ ⊢A ]) (typv≡T [ [wkn] Γ⊢ ⊢A ])

opres-typing^into : {knd : OpKnd}
                  → {Γ : Ctx}         → Γ ⊢
                  → {B : Typ Γ}       → Γ ⊢ B
                  → {A : Typ Γ}       → Γ ⊢ A ≡ B
                  → (x : opres knd Γ) → opres-typing knd x A
                  → Γ ⊢ opres^into x B ∷ B
opres-typing^into {Wkn} Γ⊢ ⊢B A≡B v refl = [`] Γ⊢ ⊢B A≡B
opres-typing^into {Sub} Γ⊢ ⊢B A≡B (inj₁ v) (inl refl) = [`] Γ⊢ ⊢B A≡B
opres-typing^into {Sub} Γ⊢ ⊢B A≡B (inj₂ t) (inr ⊢A t∷) = conv Γ⊢ ⊢A ⊢B t∷ A≡B
opres-typing^into {Rew} Γ⊢ ⊢B A≡B x (inj₁ refl)   = [`] Γ⊢ ⊢B A≡B
opres-typing^into {Rew} Γ⊢ ⊢B A≡B x (inj₂ ⊢typv ⊢A typv≡A) = [`] Γ⊢ ⊢B (trans Γ⊢ ⊢typv ⊢A ⊢B typv≡A A≡B)

{- *** -}

ops-typ-eqv (refl Γ⊢ ⊢A)                ⊢σ∷ = refl (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ])
ops-typ-eqv (trans Γ⊢ ⊢A ⊢B ⊢C A≡B B≡C) ⊢σ∷ = trans (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (⊢C [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (B≡C [ ⊢σ∷ ])
ops-typ-eqv (symm Γ⊢ ⊢A ⊢B A≡B)         ⊢σ∷ = symm (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])

ops-typ-eqv {σ = σ} (Π₁ {Γ} Γ⊢ {A} {B} ⊢A ⊢B A≡B {F} ⊢F) ⊢σ∷
  rewrite ≅-to-≡ (rew-ops-typ F σ A B 𝟙)
  = Π₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
ops-typ-eqv {σ = σ} (Π₂ {Γ} Γ⊢ {A} ⊢A ⊢F ⊢G F≡G) ⊢σ∷
  = Π₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
ops-typ-eqv {σ = σ} (E Γ⊢ t∷ u∷ t≡u) ⊢σ∷ = E (Γ⊢ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ])

ops-trm-eqv {σ = σ} (β {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷ {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (sub-ops-trm f σ A t 𝟙))
      (≅-symm (sub-ops-typ F σ A t 𝟙))
      (β (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (t∷ [ ⊢σ∷ ]))
ops-trm-eqv {knd = Wkn} {σ = σ} (η {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl refl (≅-trm-·
        refl
        (nxt-ops-typ A σ A 𝟙)
        (nxt-ops-typ F σ A (𝟙 , A))
        (nxt-ops-trm f σ A 𝟙)
        (≅-trm-` refl (nxt-ops-typ A σ A 𝟙) refl))))
      refl
      (η (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ ⊢σ∷ ]))
ops-trm-eqv {knd = Sub} {σ = σ} (η {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl refl (≅-trm-·
        refl
        (nxt-ops-typ A σ A 𝟙)
        (nxt-ops-typ F σ A (𝟙 , A))
        (nxt-ops-trm f σ A 𝟙)
        (≅-trm-` refl (nxt-ops-typ A σ A 𝟙) refl))))
      refl
      (η (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ ⊢σ∷ ]))
ops-trm-eqv {knd = Rew} {σ = σ} (η {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl refl (≅-trm-·
        refl
        (nxt-ops-typ A σ A 𝟙)
        (nxt-ops-typ F σ A (𝟙 , A))
        (nxt-ops-trm f σ A 𝟙)
        (≅-trm-` refl (nxt-ops-typ A σ A 𝟙) refl))))
      refl
      (η (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ ⊢σ∷ ]))

ops-trm-eqv (refl Γ⊢ ⊢A t∷)                ⊢σ∷ = refl (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ])
ops-trm-eqv (trans Γ⊢ ⊢A s∷ t∷ u∷ A≡B B≡C) ⊢σ∷ = trans (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (s∷ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (B≡C [ ⊢σ∷ ])
ops-trm-eqv (symm Γ⊢ ⊢A t∷ u∷ t≡u)         ⊢σ∷ = symm (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ])

ops-trm-eqv (conv Γ⊢ ⊢A ⊢B t∷A u∷A t≡u A≡B) ⊢σ∷ = conv (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷A [ ⊢σ∷ ]) (u∷A [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])

ops-trm-eqv {σ = σ} (ƛ₁ {Γ} Γ⊢ {A} {B} ⊢A ⊢B A≡B {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl (rew-ops-typ F σ A B 𝟙) (rew-ops-trm f σ A B 𝟙)))
      refl
      (ƛ₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
ops-trm-eqv {σ = σ} (ƛ₂ {Γ} Γ⊢ {A} ⊢A ⊢F ⊢G F≡G f∷) ⊢σ∷
  = ƛ₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
ops-trm-eqv {σ = σ} (ƛ₃ {Γ} Γ⊢ {A} ⊢A ⊢F f∷ g∷ f≡g) ⊢σ∷
  = ƛ₃ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ]) (g∷ [ ⊢σ↑∷ ]) (f≡g [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A

ops-trm-eqv {σ = σ} (·₁ {Γ} Γ⊢ {A} {C} ⊢A ⊢C A≡C {F} ⊢F f∷ {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-· refl refl (rew-ops-typ F σ A C 𝟙) refl refl))
      (≅-symm (sub-ops-typ F σ _ t 𝟙))
      (·₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢C [ ⊢σ∷ ]) (A≡C [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
ops-trm-eqv {σ = σ} (·₂ {Γ} Γ⊢ {A} ⊢A {F} ⊢F ⊢G F≡G f∷ {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-ops-typ F σ _ t 𝟙))
      (·₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
ops-trm-eqv {σ = σ} (·₃ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ g∷ f≡g {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-ops-typ F σ _ t 𝟙))
      (·₃ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (g∷ [ ⊢σ∷ ]) (f≡g [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
ops-trm-eqv {σ = σ} (·₄ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ {t} t∷ u∷ t≡u) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-ops-typ F σ _ t 𝟙))
      (·₄ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷ops
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A

{- *** -}

ops-ctx-typing Γ⊢          ([wkn] _ ⊢A)       = [,] Γ⊢ ⊢A
ops-ctx-typing ([,] Γ⊢ ⊢A) ([sub] _ _ t∷)     = Γ⊢
ops-ctx-typing ([,] Γ⊢ ⊢A) ([rew] _ _ ⊢B A≡B) = [,] Γ⊢ ⊢B
ops-ctx-typing ([,] Γ⊢ ⊢A) ([,] _ ⊢σ∷ _)      = [,] (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ])

ops-var-typing : {knd : OpKnd} {Γ : Ctx} (v : Var Γ) (σ : Ops knd Γ) → Γ ⊢ σ ∷ops → Γ [ σ ] ⊢ → opres-typing knd (v [ σ ]) (var-typ v [ σ ])
ops-var-typing v     (wkn A)   _ _
  = refl
ops-var-typing z     (sub {Γ} {A} t) ([sub] Γ⊢ ⊢A t∷) _
  rewrite ≅-to-≡ (wkn-sub-typ A A t 𝟙)
  = inr ⊢A t∷
ops-var-typing (s v) (sub {Γ} {A} t) ([sub] Γ⊢ ⊢A t∷) _
  rewrite ≅-to-≡ (wkn-sub-typ (var-typ v) A t 𝟙)
  = inl refl
ops-var-typing z     (rew {Γ} A B) ([rew] Γ⊢ ⊢A ⊢B B≡A) _
  = inj₂ (⊢B [ [wkn] Γ⊢ ⊢B ]) (p (⊢A [ [wkn] Γ⊢ ⊢B ])) (q (B≡A [ [wkn] Γ⊢ ⊢B ]))
  where
    p : Γ , B ⊢ A [ wkn B ]
      → Γ , B ⊢ A [ wkn A ] [ rew A B ]
    p x rewrite ≅-to-≡ (wkn-rew-typ A A B 𝟙) = x
    q : Γ , B ⊢ B [ wkn B ] ≡ A [ wkn B ]
      → Γ , B ⊢ B [ wkn B ] ≡ A [ wkn A ] [ rew A B ]
    q x rewrite ≅-to-≡ (wkn-rew-typ A A B 𝟙) = x
ops-var-typing (s v) (rew A B) ([rew] Γ⊢ ⊢A ⊢B B≡A) _
  rewrite ≅-to-≡ (wkn-rew-typ (var-typ v) A B 𝟙)
  = inj₁ refl
ops-var-typing {knd = knd}
               z     (σ , A) ([,] Γ⊢ ⊢σ∷ ⊢A) ([,] Γ[σ]⊢ Γ[σ]⊢A[σ])
  rewrite ≅-to-≡ (nxt-ops-typ A σ A 𝟙)
  = opres-typing^zro knd (A [ σ ])
ops-var-typing {knd = knd}
               (s v) (σ , A) ([,] Γ⊢ ⊢σ∷ ⊢A) ([,] Γ[σ]⊢ Γ[σ]⊢A[σ])
  rewrite ≅-to-≡ (nxt-ops-typ (var-typ v) σ A 𝟙)
  = opres-typing^nxt knd Γ[σ]⊢ Γ[σ]⊢A[σ] (ops-var-typing v σ ⊢σ∷ Γ[σ]⊢)

ops-typ-typing ([Π] Γ⊢ ⊢A ⊢F) ⊢σ∷ = [Π] (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ])
ops-typ-typing ([U] Γ⊢)       ⊢σ∷ = [U] (Γ⊢ [ ⊢σ∷ ])
ops-typ-typing ([E] Γ⊢ t∷)    ⊢σ∷ = [E] (Γ⊢ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ])

ops-trm-typing {σ = σ}
               (conv Γ⊢ ⊢A ⊢B t∷ A≡B)
               ⊢σ∷
  = conv (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])
ops-trm-typing {knd = knd}
               {σ = σ}
               ([`] {Γ} Γ⊢ {A} ⊢A {v} typv≡A)
               ⊢σ∷
  = opres-typing^into (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (typv≡A [ ⊢σ∷ ]) (v [ σ ]) (ops-var-typing v σ ⊢σ∷ (Γ⊢ [ ⊢σ∷ ]))
ops-trm-typing ([ƛ] Γ⊢ ⊢A ⊢F f∷)
               ⊢σ∷
  = [ƛ] (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ [,] Γ⊢ ⊢σ∷ ⊢A ])
ops-trm-typing {σ = σ}
               ([·] {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷ {t} t∷)
               ⊢σ∷
  rewrite ≅-to-≡ (sub-ops-typ F σ A t 𝟙)
  = [·] (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ] ) (f∷ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ])

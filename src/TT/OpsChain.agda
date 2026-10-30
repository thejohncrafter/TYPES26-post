module TT.OpsChain where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import OpsNotation
open import TT.Syntax
open import TT.Ops
open import TT.Telescope
open import TT.HEqLemmas

{- *** -}

into-var⊎trm : {knd : OpKnd} {Γ : Ctx} (x : opres knd Γ) → Var Γ ⊎ Trm Γ
into-var⊎trm {Wkn} v = inj₁ v
into-var⊎trm {Sub} x = x
into-var⊎trm {Rew} v = inj₁ v

≅-into-var⊎trm
  : {knd : OpKnd}
  → {Γ : Ctx} {x : opres knd Γ}
  → {Δ : Ctx} {y : opres knd Δ}
  → Γ ≅ Δ → x ≅ y
  → into-var⊎trm x ≅ into-var⊎trm y
≅-into-var⊎trm refl refl = refl

{- *** -}

data OpsChain (Γ : Ctx) : Set where
  end : OpsChain Γ
  _⨟_ : {knd : OpKnd}
      → (σ : Ops knd Γ)
      → (c : OpsChain (Γ [ σ ]))
      → OpsChain Γ

infixr 10 _⨟_

ops-chain-ctx : (Γ : Ctx)
              → (c : OpsChain Γ)
              → Ctx
ops-chain-var : {Γ : Ctx} (v : Var Γ)
              → (c : OpsChain Γ)
              → Var (ops-chain-ctx Γ c) ⊎ Trm (ops-chain-ctx Γ c)
ops-chain-typ : {Γ : Ctx} (A : Typ Γ)
              → (c : OpsChain Γ)
              → Typ (ops-chain-ctx Γ c)
ops-chain-trm : {Γ : Ctx} (t : Trm Γ)
              → (c : OpsChain Γ)
              → Trm (ops-chain-ctx Γ c)

ops-chain-var⊎trm : {Γ : Ctx} (x : Var Γ ⊎ Trm Γ)
                  → (c : OpsChain Γ)
                  → Var (ops-chain-ctx Γ c) ⊎ Trm (ops-chain-ctx Γ c)

instance
  denote-ops-chain-ctx : OpsNotation Ctx OpsChain (λ _ _ → Ctx)
  _[_] ⦃ denote-ops-chain-ctx ⦄ = ops-chain-ctx
  denote-ops-chain-var : {Γ : Ctx} → OpsNotation (Var Γ) (λ _ → OpsChain Γ) (λ _ c → Var (Γ [ c ]) ⊎ Trm (Γ [ c ]))
  _[_] ⦃ denote-ops-chain-var ⦄ = ops-chain-var
  denote-ops-chain-typ : {Γ : Ctx} → OpsNotation (Typ Γ) (λ _ → OpsChain Γ) (λ _ c → Typ (Γ [ c ]))
  _[_] ⦃ denote-ops-chain-typ ⦄ = ops-chain-typ
  denote-ops-chain-trm : {Γ : Ctx} → OpsNotation (Trm Γ) (λ _ → OpsChain Γ) (λ _ c → Trm (Γ [ c ]))
  _[_] ⦃ denote-ops-chain-trm ⦄ = ops-chain-trm
  
  denote-ops-chain-var⊎trm : {Γ : Ctx} → OpsNotation (Var Γ ⊎ Trm Γ) (λ _ → OpsChain Γ) (λ _ c → Var (Γ [ c ]) ⊎ Trm (Γ [ c ]))
  _[_] ⦃ denote-ops-chain-var⊎trm ⦄ = ops-chain-var⊎trm

{-# DISPLAY ops-chain-ctx = _[_] #-}
{-# DISPLAY ops-chain-var = _[_] #-}
{-# DISPLAY ops-chain-typ = _[_] #-}
{-# DISPLAY ops-chain-trm = _[_] #-}

{-# DISPLAY ops-chain-var⊎trm = _[_] #-}

tele-ops-chain : {Γ Δ : Ctx} → Telescope Γ Δ → OpsChain Γ → OpsChain Δ

instance
  denote-tele-ops-chain : Extendable OpsChain
  tele ⦃ denote-tele-ops-chain ⦄ = tele-ops-chain

{-# DISPLAY tele-ops-chain = tele #-}

tele-ops-chain te end     = end
tele-ops-chain te (σ ⨟ c) = tele te σ ⨟ tele (te [ σ ]) c

ops-chain-ctx Γ end     = Γ
ops-chain-ctx Γ (σ ⨟ c) = Γ [ σ ] [ c ]

ops-chain-var v end = inj₁ v
ops-chain-var v (σ ⨟ c) = into-var⊎trm (v [ σ ]) [ c ]

ops-chain-typ A end     = A
ops-chain-typ A (σ ⨟ c) = A [ σ ] [ c ]

ops-chain-trm t end     = t
ops-chain-trm t (σ ⨟ c) = t [ σ ] [ c ]

ops-chain-var⊎trm x end     = x
ops-chain-var⊎trm x (σ ⨟ c) = x [ σ ] [ c ]

{- *** -}

≅-ops-chain-⨟
  : {kndₗ : OpKnd} {Γ : Ctx} {σ : Ops kndₗ Γ} {c : OpsChain (Γ [ σ ])}
  → {kndᵣ : OpKnd} {Δ : Ctx} {τ : Ops kndᵣ Δ} {d : OpsChain (Δ [ τ ])}
  → kndₗ ≅ kndᵣ → Γ ≅ Δ → σ ≅ τ → c ≅ d
  → σ ⨟ c ≅ τ ⨟ d
≅-ops-chain-⨟ refl refl refl refl = refl

≅-ops-chain-ctx
  : {Γ : Ctx} {c : OpsChain Γ}
  → {Δ : Ctx} {d : OpsChain Δ}
  → Γ ≅ Δ → c ≅ d
  → Γ [ c ] ≅ Δ [ d ]
≅-ops-chain-ctx refl refl = refl

≅-ops-chain-var
  : {Γ : Ctx} {v : Var Γ} {c : OpsChain Γ}
  → {Δ : Ctx} {w : Var Δ} {d : OpsChain Δ}
  → Γ ≅ Δ → v ≅ w → c ≅ d
  → v [ c ] ≅ w [ d ]
≅-ops-chain-var refl refl refl = refl

≅-ops-chain-typ
  : {Γ : Ctx} {A : Typ Γ} {c : OpsChain Γ}
  → {Δ : Ctx} {B : Typ Δ} {d : OpsChain Δ}
  → Γ ≅ Δ → A ≅ B → c ≅ d
  → A [ c ] ≅ B [ d ]
≅-ops-chain-typ refl refl refl = refl

≅-ops-chain-trm
  : {Γ : Ctx} {t : Trm Γ} {c : OpsChain Γ}
  → {Δ : Ctx} {u : Trm Δ} {d : OpsChain Δ}
  → Γ ≅ Δ → t ≅ u → c ≅ d
  → t [ c ] ≅ u [ d ]
≅-ops-chain-trm refl refl refl = refl

≅-ops-chain-var⊎trm
  : {Γ : Ctx} {x : Var Γ ⊎ Trm Γ} {c : OpsChain Γ}
  → {Δ : Ctx} {y : Var Δ ⊎ Trm Δ} {d : OpsChain Δ}
  → Γ ≅ Δ → x ≅ y → c ≅ d
  → x [ c ] ≅ y [ d ]
≅-ops-chain-var⊎trm refl refl refl = refl

tele-ops-chain-𝟙
  : {Γ : Ctx} (c : OpsChain Γ)
  → tele 𝟙 c ≅ c
tele-ops-chain-𝟙 end     = refl
tele-ops-chain-𝟙 (σ ⨟ c) = ≅-ops-chain-⨟ refl refl refl (tele-ops-chain-𝟙 c)

ops-opres^into
  : {knd knd' : OpKnd} {Γ : Ctx} (r : opres knd Γ) (A : Typ Γ) (σ : Ops knd' Γ)
  → opres^into r A [ σ ] ≅ opres^into (into-var⊎trm r [ σ ]) (A [ σ ])
ops-opres^into {Wkn} {knd} v        A σ with knd
... | Wkn = refl
... | Sub = refl
... | Rew = refl
ops-opres^into {Sub} {knd} (inj₁ v) A σ with knd
... | Wkn = refl
... | Sub = refl
... | Rew = refl
ops-opres^into {Sub} {knd} (inj₂ t) A σ = refl
ops-opres^into {Rew} {knd} v        A σ with knd
... | Wkn = refl
... | Sub = refl
... | Rew = refl

ops-chain-opres^into
  : {knd : OpKnd} {Γ : Ctx} (r : opres knd Γ) (A : Typ Γ) (c : OpsChain Γ)
  → opres^into r A [ c ] ≅ opres^into (into-var⊎trm r [ c ]) (A [ c ])
ops-chain-opres^into {knd} r A end with knd
... | Wkn = refl
... | Sub = refl
... | Rew = refl
ops-chain-opres^into r A (σ ⨟ c) =
  begin
    opres^into r A [ σ ] [ c ]
  ≅⟨ ≅-ops-chain-trm {_} {_} {c} refl (ops-opres^into r A σ) refl ⟩
    opres^into (into-var⊎trm r [ σ ]) (A [ σ ]) [ c ]
  ≅⟨ ops-chain-opres^into (into-var⊎trm r [ σ ]) (A [ σ ]) c ⟩
    opres^into (into-var⊎trm r [ σ ] [ c ]) (A [ σ ] [ c ])
  ∎

{- *** -}

cong-ops-chain-var⊎trm-inj₁
  : {Γ : Ctx} {v : Var Γ}
  → {Δ : Ctx} {w : Var Δ}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → v [ tele teₗ cₗ ] ≅ w [ tele teᵣ cᵣ ]
  → inj₁ v [ tele teₗ cₗ ] ≅ inj₁ w [ tele teᵣ cᵣ ]
cong-ops-chain-var⊎trm-inj₁ teₗ end     teᵣ end     = λ _ p → p
cong-ops-chain-var⊎trm-inj₁ teₗ (_⨟_ {kndₗ} σ l) teᵣ end with kndₗ
... | Wkn = λ z₁ z₂ → z₂
... | Rew = λ z₁ z₂ → z₂
... | Sub = λ z₁ z₂ → z₂
cong-ops-chain-var⊎trm-inj₁ teₗ end     teᵣ (_⨟_ {kndᵣ} τ r) with kndᵣ
... | Wkn = λ z₁ z₂ → z₂
... | Rew = λ z₁ z₂ → z₂
... | Sub = λ z₁ z₂ → z₂
cong-ops-chain-var⊎trm-inj₁ teₗ (_⨟_ {kndₗ} σ l) teᵣ (_⨟_ {kndᵣ} τ r) with kndₗ | kndᵣ
... | Wkn | Wkn = λ z₁ z₂ → z₂
... | Sub | Wkn = λ z₁ z₂ → z₂
... | Rew | Wkn = λ z₁ z₂ → z₂
... | Wkn | Sub = λ z₁ z₂ → z₂
... | Sub | Sub = λ z₁ z₂ → z₂
... | Rew | Sub = λ z₁ z₂ → z₂
... | Wkn | Rew = λ z₁ z₂ → z₂
... | Sub | Rew = λ z₁ z₂ → z₂
... | Rew | Rew = λ z₁ z₂ → z₂

cong-ops-chain-var⊎trm-inj₂
  : {Γ : Ctx} {t : Trm Γ}
  → {Δ : Ctx} {u : Trm Δ}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → t [ tele teₗ cₗ ] ≅ u [ tele teᵣ cᵣ ]
  → inj₂ t [ tele teₗ cₗ ] ≅ inj₂ u [ tele teᵣ cᵣ ]
cong-ops-chain-var⊎trm-inj₂ teₗ end     teᵣ end     = ≅-var⊎trm-inj₂
cong-ops-chain-var⊎trm-inj₂ teₗ (σ ⨟ l) teᵣ end     = cong-ops-chain-var⊎trm-inj₂ (teₗ [ σ ]) l   teᵣ         end
cong-ops-chain-var⊎trm-inj₂ teₗ end     teᵣ (τ ⨟ r) = cong-ops-chain-var⊎trm-inj₂ teₗ         end (teᵣ [ τ ]) r
cong-ops-chain-var⊎trm-inj₂ teₗ (σ ⨟ l) teᵣ (τ ⨟ r) = cong-ops-chain-var⊎trm-inj₂ (teₗ [ σ ]) l   (teᵣ [ τ ]) r

cong-ops-chain-ctx-,
  : {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → A [ tele teₗ cₗ ] ≅ B [ tele teᵣ cᵣ ]
  → (Γ , A) [ tele (teₗ , A) cₗ ] ≅ (Δ , B) [ tele (teᵣ , B) cᵣ ]
cong-ops-chain-ctx-, teₗ end     teᵣ end     = ≅-ctx-,
cong-ops-chain-ctx-, teₗ (σ ⨟ l) teᵣ end     = cong-ops-chain-ctx-, (teₗ [ σ ]) l   teᵣ         end
cong-ops-chain-ctx-, teₗ end     teᵣ (τ ⨟ r) = cong-ops-chain-ctx-, teₗ         end (teᵣ [ τ ]) r
cong-ops-chain-ctx-, teₗ (σ ⨟ l) teᵣ (τ ⨟ r) = cong-ops-chain-ctx-, (teₗ [ σ ]) l   (teᵣ [ τ ]) r

cong-ops-chain-var-z
  : {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → A [ tele teₗ cₗ ] ≅ B [ tele teᵣ cᵣ ]
  → z [ tele (teₗ , A) cₗ ] ≅ z [ tele (teᵣ , B) cᵣ ]
cong-ops-chain-var-z {Γ} {A} {Δ} {B}
                     teₗ end              teᵣ end
                     p₁ p₂ = ≅-var⊎trm-inj₁ (≅-ctx-, p₁ p₂) (≅-var-z p₁ p₂)
cong-ops-chain-var-z {Γ} {A} {Δ} {B}
                     teₗ (_⨟_ {kndₗ} σ l) teᵣ end
                     p₁ p₂ with kndₗ
... | Wkn = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ , B) end
                                        (cong-ops-chain-ctx-, (teₗ [ σ ]) l teᵣ end p₁ p₂)
                                        (cong-ops-chain-var-z (teₗ [ σ ]) l teᵣ end p₁ p₂)
... | Sub = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ , B) end
                                        (cong-ops-chain-ctx-, (teₗ [ σ ]) l teᵣ end p₁ p₂)
                                        (cong-ops-chain-var-z (teₗ [ σ ]) l teᵣ end p₁ p₂)
... | Rew = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ , B) end
                                        (cong-ops-chain-ctx-, (teₗ [ σ ]) l teᵣ end p₁ p₂)
                                        (cong-ops-chain-var-z (teₗ [ σ ]) l teᵣ end p₁ p₂)
cong-ops-chain-var-z {Γ} {A} {Δ} {B}
                     teₗ end              teᵣ (_⨟_ {kndᵣ} τ r)
                     p₁ p₂ with kndᵣ
... | Wkn = cong-ops-chain-var⊎trm-inj₁ (teₗ , A) end (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                        (cong-ops-chain-ctx-, teₗ end (teᵣ [ τ ]) r p₁ p₂)
                                        (cong-ops-chain-var-z teₗ end (teᵣ [ τ ]) r p₁ p₂)
... | Sub = cong-ops-chain-var⊎trm-inj₁ (teₗ , A) end (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                        (cong-ops-chain-ctx-, teₗ end (teᵣ [ τ ]) r p₁ p₂)
                                        (cong-ops-chain-var-z teₗ end (teᵣ [ τ ]) r p₁ p₂)
... | Rew = cong-ops-chain-var⊎trm-inj₁ (teₗ , A) end (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                        (cong-ops-chain-ctx-, teₗ end (teᵣ [ τ ]) r p₁ p₂)
                                        (cong-ops-chain-var-z teₗ end (teᵣ [ τ ]) r p₁ p₂)
cong-ops-chain-var-z {Γ} {A} {Δ} {B}
                     teₗ (_⨟_ {kndₗ} σ l) teᵣ (_⨟_ {kndᵣ} τ r)
                     p₁ p₂ with kndₗ | kndᵣ
... | Wkn | Wkn = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
... | Sub | Wkn = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
... | Rew | Wkn = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
... | Wkn | Sub = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
... | Sub | Sub = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
... | Rew | Sub = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
... | Wkn | Rew = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
... | Sub | Rew = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
... | Rew | Rew = cong-ops-chain-var⊎trm-inj₁ (teₗ [ σ ] , A [ tele teₗ σ ]) l (teᵣ [ τ ] , B [ tele teᵣ τ ]) r
                                              (cong-ops-chain-ctx-, (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)
                                              (cong-ops-chain-var-z (teₗ [ σ ]) l (teᵣ [ τ ]) r p₁ p₂)

cong-ops-chain-typ-Π
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → A [ tele teₗ cₗ ] ≅ B [ tele teᵣ cᵣ ]
  → F [ tele (teₗ , A) cₗ ] ≅ G [ tele (teᵣ , B) cᵣ ]
  → Π A F [ tele teₗ cₗ ] ≅ Π B G [ tele teᵣ cᵣ ]
cong-ops-chain-typ-Π teₗ end     teᵣ end     = ≅-typ-Π
cong-ops-chain-typ-Π teₗ (σ ⨟ l) teᵣ end     = cong-ops-chain-typ-Π (teₗ [ σ ]) l   teᵣ         end
cong-ops-chain-typ-Π teₗ end     teᵣ (τ ⨟ r) = cong-ops-chain-typ-Π teₗ         end (teᵣ [ τ ]) r
cong-ops-chain-typ-Π teₗ (σ ⨟ l) teᵣ (τ ⨟ r) = cong-ops-chain-typ-Π (teₗ [ σ ]) l   (teᵣ [ τ ]) r

cong-ops-chain-typ-U
  : {Γ : Ctx}
  → {Δ : Ctx}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → U [ tele teₗ cₗ ] ≅ U [ tele teᵣ cᵣ ]
cong-ops-chain-typ-U teₗ end     teᵣ end     = ≅-typ-U
cong-ops-chain-typ-U teₗ (σ ⨟ l) teᵣ end     = cong-ops-chain-typ-U (teₗ [ σ ]) l   teᵣ         end
cong-ops-chain-typ-U teₗ end     teᵣ (τ ⨟ r) = cong-ops-chain-typ-U teₗ         end (teᵣ [ τ ]) r
cong-ops-chain-typ-U teₗ (σ ⨟ l) teᵣ (τ ⨟ r) = cong-ops-chain-typ-U (teₗ [ σ ]) l   (teᵣ [ τ ]) r

cong-ops-chain-typ-E
  : {Γ : Ctx} {t : Trm Γ}
  → {Δ : Ctx} {u : Trm Δ}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → t [ tele teₗ cₗ ] ≅ u [ tele teᵣ cᵣ ]
  → E t [ tele teₗ cₗ ] ≅ E u [ tele teᵣ cᵣ ]
cong-ops-chain-typ-E teₗ end     teᵣ end     = ≅-typ-E
cong-ops-chain-typ-E teₗ (σ ⨟ l) teᵣ end     = cong-ops-chain-typ-E (teₗ [ σ ]) l   teᵣ         end
cong-ops-chain-typ-E teₗ end     teᵣ (τ ⨟ r) = cong-ops-chain-typ-E teₗ         end (teᵣ [ τ ]) r
cong-ops-chain-typ-E teₗ (σ ⨟ l) teᵣ (τ ⨟ r) = cong-ops-chain-typ-E (teₗ [ σ ]) l   (teᵣ [ τ ]) r

cong-ops-chain-trm-`
  : {Γ : Ctx} {A : Typ Γ} {v : Var Γ}
  → {Δ : Ctx} {B : Typ Δ} {w : Var Δ}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → A [ tele teₗ cₗ ] ≅ B [ tele teᵣ cᵣ ]
  → v [ tele teₗ cₗ ] ≅ w [ tele teᵣ cᵣ ]
  → ` A v [ tele teₗ cₗ ] ≅ ` B w [ tele teᵣ cᵣ ]
cong-ops-chain-trm-` teₗ end     teᵣ end     p₁ p₂ p₃ = ≅-trm-` p₁ p₂ (inj-var⊎trm-inj₁ p₁ p₃)
cong-ops-chain-trm-` {Γ} {A} {v} {Δ} {B} {w}
                     teₗ (σ ⨟ l) teᵣ end     p₁ p₂ p₃ =
  begin
    opres^into (v [ tele teₗ σ ]) (A [ tele teₗ σ ]) [
    tele-ops-chain (teₗ [ σ ]) l ]
  ≅⟨ ops-chain-opres^into (v [ tele teₗ σ ]) (A [ tele teₗ σ ]) (tele-ops-chain (teₗ [ σ ]) l) ⟩
    opres^into (into-var⊎trm (v [ tele teₗ σ ]) [ tele-ops-chain (teₗ [ σ ]) l ])
               (A [ tele teₗ σ ] [ tele-ops-chain (teₗ [ σ ]) l ])
  ≅⟨ ≅-opres^into p₁ p₃ p₂ ⟩
    ` B w
  ∎
cong-ops-chain-trm-` {Γ} {A} {v} {Δ} {B} {w}
                     teₗ end     teᵣ (τ ⨟ r) p₁ p₂ p₃ =
  begin
    ` A v
  ≅⟨ ≅-opres^into p₁ p₃ p₂ ⟩
    opres^into (into-var⊎trm (w [ tele teᵣ τ ]) [ tele-ops-chain (teᵣ [ τ ]) r ])
               (B [ tele teᵣ τ ] [ tele-ops-chain (teᵣ [ τ ]) r ])
  ≅⟨ ops-chain-opres^into (w [ tele teᵣ τ ]) (B [ tele teᵣ τ ]) (tele-ops-chain (teᵣ [ τ ]) r) ⟨
    opres^into (w [ tele teᵣ τ ]) (B [ tele teᵣ τ ])
    [ tele-ops-chain (teᵣ [ τ ]) r ]
  ∎
cong-ops-chain-trm-` {Γ} {A} {v} {Δ} {B} {w}
                     teₗ (σ ⨟ l) teᵣ (τ ⨟ r) p₁ p₂ p₃ =
  begin
    opres^into (v [ tele teₗ σ ]) (A [ tele teₗ σ ])
    [ tele-ops-chain (teₗ [ σ ]) l ]
  ≅⟨ ops-chain-opres^into (v [ tele teₗ σ ]) (A [ tele teₗ σ ]) (tele-ops-chain (teₗ [ σ ]) l) ⟩
    opres^into (into-var⊎trm (v [ tele teₗ σ ]) [ tele-ops-chain (teₗ [ σ ]) l ])
               (A [ tele teₗ σ ] [ tele-ops-chain (teₗ [ σ ]) l ])
  ≅⟨ ≅-opres^into p₁ p₃ p₂ ⟩
    opres^into (into-var⊎trm (w [ tele teᵣ τ ]) [ tele-ops-chain (teᵣ [ τ ]) r ])
               (B [ tele teᵣ τ ] [ tele-ops-chain (teᵣ [ τ ]) r ])
  ≅⟨ ops-chain-opres^into (w [ tele teᵣ τ ]) (B [ tele teᵣ τ ]) (tele-ops-chain (teᵣ [ τ ]) r) ⟨
    opres^into (w [ tele teᵣ τ ]) (B [ tele teᵣ τ ])
    [ tele-ops-chain (teᵣ [ τ ]) r ]
  ∎

cong-ops-chain-trm-ƛ
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm (Γ , A)}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)} {g : Trm (Δ , B)}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → A [ tele teₗ cₗ ] ≅ B [ tele teᵣ cᵣ ]
  → F [ tele (teₗ , A) cₗ ] ≅ G [ tele (teᵣ , B) cᵣ ]
  → f [ tele (teₗ , A) cₗ ] ≅ g [ tele (teᵣ , B) cᵣ ]
  → ƛ A F f [ tele teₗ cₗ ] ≅ ƛ B G g [ tele teᵣ cᵣ ]
cong-ops-chain-trm-ƛ teₗ end     teᵣ end     = ≅-trm-ƛ
cong-ops-chain-trm-ƛ teₗ (σ ⨟ l) teᵣ end     = cong-ops-chain-trm-ƛ (teₗ [ σ ]) l   teᵣ         end
cong-ops-chain-trm-ƛ teₗ end     teᵣ (τ ⨟ r) = cong-ops-chain-trm-ƛ teₗ         end (teᵣ [ τ ]) r
cong-ops-chain-trm-ƛ teₗ (σ ⨟ l) teᵣ (τ ⨟ r) = cong-ops-chain-trm-ƛ (teₗ [ σ ]) l   (teᵣ [ τ ]) r

cong-ops-chain-trm-·
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm Γ} {t : Trm Γ}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)} {g : Trm Δ} {u : Trm Δ}
  → {Θ : Ctx} (teₗ : Telescope Θ Γ) (cₗ : OpsChain Θ)
  → {Ξ : Ctx} (teᵣ : Telescope Ξ Δ) (cᵣ : OpsChain Ξ)
  → Γ [ tele teₗ cₗ ] ≅ Δ [ tele teᵣ cᵣ ]
  → A [ tele teₗ cₗ ] ≅ B [ tele teᵣ cᵣ ]
  → F [ tele (teₗ , A) cₗ ] ≅ G [ tele (teᵣ , B) cᵣ ]
  → f [ tele teₗ cₗ ] ≅ g [ tele teᵣ cᵣ ]
  → t [ tele teₗ cₗ ] ≅ u [ tele teᵣ cᵣ ]
  → · A F f t [ tele teₗ cₗ ] ≅ · B G g u [ tele teᵣ cᵣ ]
cong-ops-chain-trm-· teₗ end     teᵣ end     = ≅-trm-·
cong-ops-chain-trm-· teₗ (σ ⨟ l) teᵣ end     = cong-ops-chain-trm-· (teₗ [ σ ]) l   teᵣ         end
cong-ops-chain-trm-· teₗ end     teᵣ (τ ⨟ r) = cong-ops-chain-trm-· teₗ         end (teᵣ [ τ ]) r
cong-ops-chain-trm-· teₗ (σ ⨟ l) teᵣ (τ ⨟ r) = cong-ops-chain-trm-· (teₗ [ σ ]) l   (teᵣ [ τ ]) r

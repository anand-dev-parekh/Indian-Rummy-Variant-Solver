# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Overview

A solver for a rummy-style family card game: given the cards on the table plus one card from your hand, decide whether *all* of them can be partitioned into valid melds, and print the arrangement.

Valid melds (as implemented in `src/solve.py`):
- **Set**: 3 or 4 cards of the same number, all distinct suits.
- **Run**: 3+ consecutive numbers of the same suit. Ace is high (Q-K-A) or low (A-2-3).

## Running

There is no build system, test suite, linter, or requirements file. The only third-party dependency is `colorama` (`pip install colorama`).

Modules use bare imports (`from card import ...`), so run from inside `src/`:

```sh
cd src
python main.py    # interactive CLI
python solve.py   # runs the hardcoded sample in solve.py's __main__ block (serves as the ad-hoc test)
```

### Interactive CLI (`main.py`)
Commands at the prompt: `a` add a card to the table (`deck`), `h` add a card to your hand, `r` remove a card from your hand, `s` solve, `c` clear the screen. Card input is case-sensitive: numbers are `2`–`10`, `JACK`, `QUEEN`, `KING`, `ACE`; suits are `HEART`, `DIAMOND`, `SPADE`, `CLUB`.

On `s`, each hand card is tried in turn: it's temporarily added to the table cards, and the first one for which the whole set solves is printed along with the piles, then removed from the hand (and stays in `deck`).

## Architecture

- `src/card.py` — `Card_Number` (2–14, Ace = 14) and `Card_Suit` enums, plus a plain `Card` class. `Card` defines no `__eq__`/`__hash__`, so card comparisons in the solver (`in`, `is`) are by **object identity**. That lets duplicate cards (same suit and number) exist as separate objects.
- `src/solve.py` — `solveInduction(d, b)` is a recursive backtracking search over the list of cards `d`:
  1. Base cases: empty → `True`; fewer than 3 cards → `False`.
  2. Tries every 3- and 4-card set that contains `d[0]`.
  3. Sorts by (suit, number), dedupes by (suit, number), and tries every contiguous slice of length 3–13 as a run, with an extra check that treats Ace as 1.
  4. Recurses on the remaining cards. Piles are appended to `b` only **after** a successful recursive call, so `b` ends up in reverse order of discovery and is left untouched when the search fails.
  
  Large triple-quoted blocks in `solve.py` are earlier, disabled versions of the algorithm (an unanchored set search and an `itertools.combinations` run search). They are kept for reference and are not live code. Performance is a known concern: the search is exponential and has no memoization.

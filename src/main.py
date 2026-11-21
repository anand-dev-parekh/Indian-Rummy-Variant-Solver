"""Interactive command line for the card game solver (uses solve_sweep)."""
import os

from colorama import Fore, Style, init

from card import Card, Card_Number, Card_Suit
from solve_sweep import solve_sweep

init(autoreset=True)   # reset colors after every print; also enables colors on Windows


# ---------------------------------------------------------------- card text
NUMBER_ALIASES = {str(n): n for n in range(2, 11)}
NUMBER_ALIASES.update({"j": 11, "jack": 11, "q": 12, "queen": 12,
                       "k": 13, "king": 13, "a": 14, "ace": 14, "1": 14})

SUIT_ALIASES = {}
for _suit, _names in {Card_Suit.HEART: ("h", "heart", "hearts", "♥"),
                      Card_Suit.DIAMOND: ("d", "diamond", "diamonds", "♦"),
                      Card_Suit.SPADE: ("s", "spade", "spades", "♠"),
                      Card_Suit.CLUB: ("c", "club", "clubs", "♣")}.items():
    for _name in _names:
        SUIT_ALIASES[_name] = _suit

SYMBOL = {Card_Suit.HEART: "♥", Card_Suit.DIAMOND: "♦", Card_Suit.SPADE: "♠", Card_Suit.CLUB: "♣"}
RANK = {11: "J", 12: "Q", 13: "K", 14: "A"}


def show_card(card):
    rank = RANK.get(card.card_number.value, str(card.card_number.value))
    color = Fore.RED if card.suit in (Card_Suit.HEART, Card_Suit.DIAMOND) else Fore.RESET
    return f"{Style.BRIGHT}{color}{rank}{SYMBOL[card.suit]}{Style.RESET_ALL}"


def show_cards(cards):
    if not cards:
        return f"{Style.DIM}(none){Style.RESET_ALL}"
    ordered = sorted(cards, key=lambda c: (c.suit.value, c.card_number.value))
    return " ".join(show_card(c) for c in ordered)


def parse_one(token):
    """'7h', '10d', 'QS', 'ace♠' -> (number, suit), or None."""
    for alias in sorted(SUIT_ALIASES, key=len, reverse=True):
        if token.endswith(alias):
            number = NUMBER_ALIASES.get(token[:-len(alias)])
            if number is not None:
                return number, SUIT_ALIASES[alias]
    return None


def parse_cards(text):
    """Parse any mix of '7h 8h' and '7 hearts'. Returns (cards, bad_tokens)."""
    tokens = text.lower().replace(",", " ").split()
    cards, bad = [], []
    i = 0
    while i < len(tokens):
        parsed = parse_one(tokens[i])
        if parsed is None and i + 1 < len(tokens) \
                and tokens[i] in NUMBER_ALIASES and tokens[i + 1] in SUIT_ALIASES:
            parsed = NUMBER_ALIASES[tokens[i]], SUIT_ALIASES[tokens[i + 1]]
            i += 1
        if parsed is None:
            bad.append(tokens[i])
        else:
            number, suit = parsed
            cards.append(Card(suit, Card_Number.from_int(number)))
        i += 1
    return cards, bad


def take_matching(pile, wanted):
    """Remove one card from pile per wanted card (matching suit and number).
    Returns (removed, missing)."""
    removed, missing = [], []
    for w in wanted:
        for c in pile:
            if c.suit == w.suit and c.card_number == w.card_number:
                pile.remove(c)
                removed.append(c)
                break
        else:
            missing.append(w)
    return removed, missing


# ---------------------------------------------------------------- output
def clear_screen():
    os.system("cls" if os.name == "nt" else "clear")


def info(msg):
    print(f"{Fore.GREEN}{msg}")


def warn(msg):
    print(f"{Fore.RED}{msg}")


def show_piles(piles):
    for pile in piles:
        if len({c.card_number for c in pile}) == 1:
            label = "Set"
            ordered = sorted(pile, key=lambda c: c.suit.value)
        else:
            label = "Run"
            low_ace = any(c.card_number.value == 2 for c in pile)
            ordered = sorted(pile, key=lambda c: 1 if (low_ace and c.card_number.value == 14)
                             else c.card_number.value)
        print(f"   {Fore.CYAN}{label}{Style.RESET_ALL}  " + " ".join(show_card(c) for c in ordered))


def show_state(table, hand):
    if not table:
        status = ""
    elif solve_sweep(list(table), []):
        status = f"  {Fore.GREEN}✓ melds on its own"
    else:
        status = f"  {Fore.YELLOW}✗ doesn't meld on its own"
    print()
    print(f"{Style.BRIGHT}Table ({len(table)}){Style.RESET_ALL}  {show_cards(table)}{status}")
    print(f"{Style.BRIGHT}Hand  ({len(hand)}){Style.RESET_ALL}  {show_cards(hand)}")


HELP = f"""
{Style.BRIGHT}Commands{Style.RESET_ALL}  (cards can go on the same line, e.g. {Fore.CYAN}a 7h 8h 9h{Style.RESET_ALL})
  {Fore.CYAN}a{Style.RESET_ALL} <cards>    add cards to the table
  {Fore.CYAN}h{Style.RESET_ALL} <cards>    add cards to your hand
  {Fore.CYAN}r{Style.RESET_ALL} <cards>    remove cards from your hand
  {Fore.CYAN}rt{Style.RESET_ALL} <cards>   remove cards from the table
  {Fore.CYAN}s{Style.RESET_ALL}            solve: find every hand card that can be played
  {Fore.CYAN}u{Style.RESET_ALL}            undo the last change
  {Fore.CYAN}n{Style.RESET_ALL}            new game (empty table and hand)
  {Fore.CYAN}c{Style.RESET_ALL}            clear the screen
  {Fore.CYAN}?{Style.RESET_ALL}            show this help
  {Fore.CYAN}q{Style.RESET_ALL}            quit

{Style.BRIGHT}Cards{Style.RESET_ALL}  number + suit, any case:  7h  10d  QS  ac  or  "7 hearts", "jack spade"
  numbers 2-10, J Q K A     suits h d s c (or heart, diamond, spade, club)
"""


# ---------------------------------------------------------------- solving
def solve(table, hand):
    """Find every playable hand card, let the user pick one, and play it.
    Returns True if a card was played."""
    if not hand:
        warn("Your hand is empty. Add cards with: h <cards>")
        return False

    playable, seen = [], set()
    for card in hand:
        key = (card.suit, card.card_number)
        if key in seen:                      # duplicate card: same answer
            continue
        seen.add(key)
        piles = []
        if solve_sweep(table + [card], piles):
            playable.append((card, piles))

    if not playable:
        warn("No card in your hand can be played.")
        return False

    print(f"\n{Style.BRIGHT}Playable:{Style.RESET_ALL}  " +
          "   ".join(f"{i}) {show_card(c)}" for i, (c, _) in enumerate(playable, 1)))

    if len(playable) == 1:
        choice = 0
    else:
        while True:
            raw = input(f"Play which? [1-{len(playable)}, Enter = 1, x = cancel] ").strip().lower()
            if raw == "x":
                return False
            if raw == "":
                choice = 0
                break
            if raw.isdigit() and 1 <= int(raw) <= len(playable):
                choice = int(raw) - 1
                break
            warn("Pick a number from the list.")

    card, piles = playable[choice]
    hand.remove(card)
    table.append(card)
    info(f"\nPlayed {show_card(card)}{Fore.GREEN}. Arrangement:")
    show_piles(piles)
    return True


# ---------------------------------------------------------------- main loop
def main():
    table, hand = [], []
    history = []                              # (table, hand) snapshots for undo

    def snapshot():
        history.append((list(table), list(hand)))

    clear_screen()
    print(f"{Style.BRIGHT}{Fore.CYAN}Card Game Solver{Style.RESET_ALL}   type {Fore.CYAN}?{Style.RESET_ALL} for help")
    show_state(table, hand)

    while True:
        try:
            line = input(f"\n{Style.BRIGHT}> {Style.RESET_ALL}").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            break
        if not line:
            continue

        cmd, _, rest = line.partition(" ")
        cmd = cmd.lower()

        if cmd in ("q", "quit", "exit"):
            break

        elif cmd in ("?", "help"):
            print(HELP)
            continue

        elif cmd == "c":
            clear_screen()

        elif cmd in ("a", "h", "r", "rt"):
            if not rest:
                where = {"a": "table", "h": "hand", "r": "remove from hand",
                         "rt": "remove from table"}[cmd]
                rest = input(f"{Fore.BLUE}Cards ({where}): {Style.RESET_ALL}")
            cards, bad = parse_cards(rest)
            if bad:
                warn(f"Didn't understand: {' '.join(bad)}   (try 7h, 10d, QS, or ? for help)")
            if cards:
                snapshot()
                if cmd == "a":
                    table.extend(cards)
                    info(f"Added to table: {show_cards(cards)}")
                elif cmd == "h":
                    hand.extend(cards)
                    info(f"Added to hand: {show_cards(cards)}")
                else:
                    pile = hand if cmd == "r" else table
                    removed, missing = take_matching(pile, cards)
                    if removed:
                        info(f"Removed: {show_cards(removed)}")
                    if missing:
                        warn(f"Not there: {show_cards(missing)}")
                    if not removed:
                        history.pop()        # nothing changed, nothing to undo

        elif cmd == "s":
            before = (list(table), list(hand))
            if solve(table, hand):
                history.append(before)

        elif cmd == "u":
            if history:
                table[:], hand[:] = history.pop()
                info("Undone.")
            else:
                warn("Nothing to undo.")

        elif cmd == "n":
            if table or hand:
                snapshot()
                table.clear()
                hand.clear()
                info("New game. (u to undo)")

        else:
            warn(f"Unknown command '{cmd}'. Type ? for help.")
            continue

        show_state(table, hand)


if __name__ == "__main__":
    main()

from card import Card, Card_Suit, Card_Number

"""

let c be the Card object, d be an array of cards in the pile, and b be the arranged piles of cards.


c: Card
d: [Card]
b: [[Card], [Card]] 


if d is 0 return true

If d is less than 3 return false

Sort the array d by Card.card_number THEN card_type

    
    # We will let x, y and z be arbitary cards in the sorted list

    * Check for all combinations where c, x, and y have the same card_number but distinct suit
    * Check for combination where c, x, y, and z have the same card_number but distinct suit


    #We will let x...z be arbitary cards in the sorted list

    *Check for all combinations where c, x..z have the same suit but connecting card_numbers
    *This will be run for length of 3=>14


"""

def solveInduction(d: list[Card], b: list[list[Card]]):
    if len(d) == 0:
        return True

    if len(d) < 3:
        return False



    """
    # Check for combinations where c, x, and y have the same card_number but distinct suit
    for c in d:
        for x in d:
            if x.card_number == c.card_number and x.suit != c.suit:
                for y in d:
                    if y.card_number == c.card_number and y.suit != c.suit and y.suit != x.suit:
                        d.remove(x)
                        d.remove(y)
                        d.remove(c)
                        b.append([x, y, c])

                        if solveInduction(d, b):
                            return True
                    
                        d.append(x)
                        d.append(y)
                        d.append(c)
                        b.remove([x, y, c])
    """    

    # Check for combinations where c, x, y, and z have the same card_number but distinct suit
    # Loop over positions, and only look at cards after the previous pick,
    # so each set is tried once instead of once per ordering.
    c = d[0]
    for i in range(1, len(d)):
        x = d[i]
        if x.card_number == c.card_number and x.suit != c.suit:
            for j in range(i + 1, len(d)):
                y = d[j]
                if y.card_number == c.card_number and y.suit != c.suit and y.suit != x.suit:


                    remaining_cards = [card for card in d if card is not x and card is not y and card is not c]
                    if solveInduction(remaining_cards, b):
                        b.append([x, y, c])
                        return True

                    for k in range(j + 1, len(d)):
                        z = d[k]
                        if z.card_number == c.card_number and z.suit != c.suit and z.suit != x.suit and z.suit != y.suit:

                            remaining_cards = [card for card in d if card is not x and card is not y and card is not c and card is not z]
                            if solveInduction(remaining_cards, b):
                                b.append([x, y, z, c])
                                return True
                    
    sorted_cards = sorted(d, key=lambda card: (card.suit.value, card.card_number.value))


    cardsIn = set()
    sorted_unique_cards = []

    for sorted_card in sorted_cards:
        if (sorted_card.suit, sorted_card.card_number,) not in cardsIn:
            cardsIn.add((sorted_card.suit, sorted_card.card_number))
            sorted_unique_cards.append(sorted_card)
    
    c = d[0] 
    # Each entry is (card, run value). Aces appear twice: once as 1 at the
    # front of their suit (for A-2-3) and once as 14 at the end (for Q-K-A).
    # The list never wraps, so K-A-2 can't come up as a slice.
    entries = [(card, card.card_number.value) for card in sorted_unique_cards]
    entries += [(card, 1) for card in sorted_unique_cards if card.card_number == Card_Number.ACE]
    entries.sort(key=lambda e: (e[0].suit.value, e[1]))

    for length in range(3, 14):
        for start_idx in range(len(entries) - length + 1):
            window = entries[start_idx: start_idx + length]

            suits = {card.suit for card, _ in window}
            if len(suits) != 1:
                continue

            # Sorted and deduped, so values are strictly increasing within a
            # suit; first-to-last spanning length - 1 means they're consecutive.
            if window[-1][1] - window[0][1] != length - 1:
                continue

            combination = [card for card, _ in window]

            # Only recurse on runs containing the anchor card c (same anchor as
            # the set search). Compare by (suit, number), not identity: with
            # duplicate decks, the deduped list may hold c's twin instead of c.
            if not any(card.suit == c.suit and card.card_number == c.card_number for card in combination):
                continue

            remaining_cards = [card for card in d if card not in combination]
            if solveInduction(remaining_cards, b):
                b.append(combination)
                return True

    """
    # Check for combinations where c, x..z have the same suit but connecting card_numbers
    for length in range(3, 14):  # Lengths from 3 to 13
        print("AA")
        for combination in itertools.combinations(d, length):
            suits = {card.suit for card in combination}

            if len(suits) == 1:  # All cards have the same suit
                card_numbers = {card.card_number.value for card in combination}

                if len(card_numbers) == length:  # Ensure unique card numbers
                    if max(card_numbers) - min(card_numbers) == length - 1:

                        remaining_cards = [card for card in d if card not in combination]
                        if solveInduction(remaining_cards, b):
                            pile = list(combination)  # Convert combination to a list
                            b.append(pile)
                            memo[tuple(d)] = b
                            return True

                    if 14 in card_numbers:
                        card_numbers.remove(14)
                        card_numbers.add(1)

                        if max(card_numbers) - min(card_numbers) == length - 1:

                            remaining_cards = [card for card in d if card not in combination]
                            if solveInduction(remaining_cards, b):
                                pile = list(combination)  # Convert combination to a list
                                b.append(pile)
                                memo[tuple(d)] = b
                                return True
    """

    return False


if __name__ == "__main__":
    


    d = [



        Card(Card_Suit.DIAMOND, Card_Number.SEVEN), Card(Card_Suit.DIAMOND, Card_Number.EIGHT), Card(Card_Suit.DIAMOND, Card_Number.NINE), 
        Card(Card_Suit.SPADE, Card_Number.SEVEN), Card(Card_Suit.SPADE, Card_Number.EIGHT), Card(Card_Suit.SPADE, Card_Number.NINE), 
        Card(Card_Suit.CLUB, Card_Number.ACE), Card(Card_Suit.CLUB, Card_Number.TWO), Card(Card_Suit.CLUB, Card_Number.THREE), 
        Card(Card_Suit.CLUB, Card_Number.FIVE), Card(Card_Suit.CLUB, Card_Number.SIX), 

        Card(Card_Suit.CLUB, Card_Number.FOUR), 
        Card(Card_Suit.HEART, Card_Number.FOUR),
        Card(Card_Suit.SPADE, Card_Number.FOUR),
        Card(Card_Suit.DIAMOND, Card_Number.FOUR),

         ]

    board = []
    s = solveInduction(d, board)
    print(s)


    for pile in board:
        for card in pile:
            print(str(card.suit) + " " + str(card.card_number))

        print("\n\n")

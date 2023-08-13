from solve import solveInduction
from card import Card, Card_Number, Card_Suit
import os
from colorama import Fore, Style




def main():

    deck = []
    hand = []


    card_suit_converter = {
        "HEART": 1,
        "DIAMOND": 2,
        "SPADE": 3,
        "CLUB": 4
    }

    card_number_converter = {
        "2": 2,
        "3": 3,
        "4": 4,
        "5": 5,
        "6": 6,
        "7": 7,
        "8": 8,
        "9": 9,
        "10": 10,
        "JACK": 11,
        "QUEEN": 12,
        "KING": 13,
        "ACE": 14
    }
    new_card = None

    while True:
        user_input = input(f"{Fore.WHITE}{Style.BRIGHT}Add new card (a) OR solve (s) OR clear (c): \n{Style.NORMAL}")
        

        #IF add new card to deck
        if (user_input == 'a'):
            card_number_string = (input(f"{Fore.BLUE}CARD NUMBER: {Style.BRIGHT}"))
            card_suit_string = (input(f"{Style.NORMAL}{Fore.BLUE}CARD SUIT: {Style.BRIGHT}"))

            try:
                card_number = card_number_converter[card_number_string]
                card_suit = card_suit_converter[card_suit_string]

                new_card = Card(Card_Suit.from_int(card_suit), Card_Number.from_int(card_number))

                deck.append(new_card)
            except:
                print(f"{Fore.RED}{Style.NORMAL}Failed to add this\n")

        elif (user_input == 'h'):
            card_number_string = (input(f"{Fore.BLUE}CARD NUMBER: {Style.BRIGHT}"))
            card_suit_string = (input(f"{Style.NORMAL}{Fore.BLUE}CARD SUIT: {Style.BRIGHT}"))

            try:
                card_number = card_number_converter[card_number_string]
                card_suit = card_suit_converter[card_suit_string]

                new_card_t = Card(Card_Suit.from_int(card_suit), Card_Number.from_int(card_number))

                hand.append(new_card_t)
            except:
                print(f"{Fore.RED}{Style.NORMAL}Failed to add this\n")

        #If solve
        elif (user_input == 's'):
            board = []

            for hand_card in hand:
                deck.append(hand_card)
                solution = solveInduction(deck, board)

                if solution: 
                    os.system('clear')
                    print(f"\n\n{Fore.GREEN}{Style.BRIGHT}SOLVED: {hand_card.suit} {hand_card.card_number}{Style.NORMAL}")
                    for pile in board:
                        for card in pile:
                            print(str(card.suit) + " " + str(card.card_number))
                        print("\n\n")

                    hand.remove(hand_card)
                    break

                else:
                    deck.remove(hand_card)
                    print(f"{Style.BRIGHT}{Fore.RED}\nCouldn't Solve {hand_card.suit} {hand_card.card_number}")

            print(f"{Style.BRIGHT}{Fore.RED}\nDONE SOLVING")

        #IF clear board
        elif (user_input == 'c'):
            os.system('clear')

        elif (user_input == 'r'):

            card_number_string = (input(f"{Fore.BLUE}CARD NUMBER: {Style.BRIGHT}"))
            card_suit_string = (input(f"{Style.NORMAL}{Fore.BLUE}CARD SUIT: {Style.BRIGHT}"))

            try:
                card_number = card_number_converter[card_number_string]
                card_suit = card_suit_converter[card_suit_string]

                for card in hand:
                    if card.card_number.value == card_number and card.suit.value == card_suit:
                        hand.remove(card)
                        print(f"{Fore.GREEN}Removed Card Sucessfully\n")

                print(f"{Fore.RED}{Style.NORMAL}DONE removing\n")
            except:
                print(f"{Fore.RED}{Style.NORMAL}Failed to remove this\n")




if __name__ == "__main__":
    main()

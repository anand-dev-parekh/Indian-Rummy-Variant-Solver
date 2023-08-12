from solve import solveInduction



def main():

    board = []
    deck = []

    while True:
        print("Add new card (suit, number) OR click s to solve")

        user_input = input("Add new card (a) OR solve (s)")

        if (user_input == 'a'):
            pass
        elif (user_input == 's'):
            board = []
            solution = solveInduction(deck, board)

            if solution:
                print("SOLVED")
            else:
                print("Couldn't Solve")



        pass



if __name__ == "__main__":
    pass

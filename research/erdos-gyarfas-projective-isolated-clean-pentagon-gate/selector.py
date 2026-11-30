def allowed(F):
    return (len(F)>=10 or
            len(F)==9 and F != tuple(map(int,'000111113')) or
            len(F)==8 and F in (tuple(map(int,'00000001')),tuple(map(int,'00000011'))))
